//! Optional interchange with system ISL. Only checked schedules can be exported.
mod checked;
use checked::Proof;
pub use checked::{Executable, import_checked, import_effectful, import_staged};
use icosa::schedule::{Anchor, Band, Entry, Mark};
use icosa::{
    Affine, Error, Level, LoopIndex, Notes, Problem, Relation, Result, Schedule, Set, Space, Times,
};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::ops::Range;
use std::process::{Command, Stdio};
use std::str::Lines;

const NOT_A_FORM: Error =
    Error::Unsupported("band needs a single affine or floor expression per member and statement");
const LOOSE: Error = Error::Unsupported("ISL leaves only the children of a set unordered");

fn invalid(error: impl std::fmt::Display) -> Error {
    Error::Invalid(format!("ISL adapter: {error}"))
}

fn isl(mode: &str, text: &str) -> Result<String> {
    if text.contains('\0') {
        return Err(invalid("embedded NUL"));
    }
    let mut child = Command::new(env!("ISL_TREE"))
        .arg(mode)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(invalid)?;
    let sent = child.stdin.take().unwrap().write_all(text.as_bytes());
    let result = child.wait_with_output().map_err(invalid)?;
    if !result.status.success() {
        return Err(invalid(String::from_utf8_lossy(&result.stderr).trim()));
    }
    sent.map_err(invalid)?;
    String::from_utf8(result.stdout).map_err(invalid)
}

/// Parse and print ISL syntax, checking structural equality after re-reading.
/// Preserves anchored and effectful nodes without authorizing execution.
pub fn canonical(text: &str) -> Result<String> {
    isl("canonical", text)
}

fn field<'a>(input: &mut Lines<'a>) -> Result<&'a str> {
    input.next().ok_or_else(|| invalid("incomplete tree"))
}

fn constant(value: usize, unordered: bool) -> Level {
    Level { value: Affine::constant(value), divisor: 1.into(), unordered }
}

fn is_form(level: &Level) -> bool {
    LoopIndex::terms(&level.value).all(|(x, _)| !matches!(x, LoopIndex::Outer(_)))
}

fn axes(count: usize) -> Vec<String> {
    (0..count).map(|axis| format!("x{axis}")).collect()
}

/// The first `width` levels of `entries`, which partition `active`, as a map.
fn functions(active: &Set, entries: Vec<Entry>, width: usize) -> Result<Relation> {
    let free = Problem::new(active.clone(), [])?;
    let map = Schedule::new(free, Times::new(entries)?, Notes::default())?.map()?;
    let axes = axes(map.by_space().next().map_or(width, |(_, time, _)| time.arity()));
    map.then(&format!("{{ [{}] -> [{}] }}", axes.join(","), axes[..width].join(",")).parse()?)
}

/// A position in the tree: the instances that reach it and the levels above it.
#[derive(Clone)]
struct Place {
    active: Set,
    levels: BTreeMap<Space, Vec<Level>>,
    depth: usize,
    branches: Vec<usize>,
    path: Vec<usize>,
}

impl Place {
    fn child(&self, index: usize, active: Set, unordered: bool) -> Self {
        let mut child = Self { active, depth: self.depth + 1, ..self.clone() };
        child.path.push(index);
        child.branches.push(self.depth);
        for space in child.active.spaces() {
            let levels = child.levels.entry(space.clone()).or_default();
            levels.push(constant(index, unordered));
        }
        child
    }

    fn entries(&self) -> Result<Vec<Entry>> {
        let entry = |space: &Space| {
            let levels = self.levels.get(space).cloned().unwrap_or_default();
            Entry::new(space.clone(), &self.active, levels, self.branches.clone(), self.depth)
        };
        self.active.spaces().map(entry).collect()
    }
}

#[derive(Default)]
struct Decoder {
    proofs: Option<Vec<Proof>>,
    current: Option<Set>,
    root: Option<Set>,
    claims: Vec<Band>,
    entries: Vec<Entry>,
    notes: Notes,
}

impl Decoder {
    fn node(&mut self, input: &mut Lines<'_>, mut at: Place) -> Result<()> {
        loop {
            match field(input)? {
                "leaf" => {
                    self.entries.extend(at.entries()?);
                    return Ok(());
                }
                "mark" => {
                    let name = field(input)?.to_owned();
                    self.notes.marks.push(Mark { path: at.path.clone(), depth: at.depth, name });
                }
                "band" => self.band(input, &mut at)?,
                kind @ ("sequence" | "set") => return self.children(input, &at, kind == "set"),
                kind @ ("guard" | "context") if self.proofs.is_some() => {
                    self.prove(&at, kind, field(input)?)?;
                }
                "context" => {
                    return Err(Error::Unsupported("ISL context constrains the active prefix"));
                }
                "guard" => return Err(Error::Unsupported("ISL guard requires a checked prefix")),
                kind @ ("expansion" | "extension") if self.current.is_some() => {
                    self.change(&mut at, kind, input)?;
                }
                "expansion" => {
                    return Err(Error::Unsupported("ISL expansion requires occurrence effects"));
                }
                "extension" => {
                    return Err(Error::Unsupported("ISL extension requires inserted effects"));
                }
                "filter" => {
                    return Err(Error::Unsupported("ISL filter outside a sequence or set"));
                }
                other => return Err(invalid(format!("unexpected ISL node {other}"))),
            }
        }
    }

    fn band(&mut self, input: &mut Lines<'_>, at: &mut Place) -> Result<()> {
        let map = field(input)?.parse::<Relation>()?.restrict_domain(&at.active)?;
        let permutable = field(input)? == "1";
        let coincident: Vec<_> = field(input)?.bytes().map(|b| b == b'1').collect();
        let option = field(input)?;

        let free = Problem::new(at.active.clone(), [])?;
        let band = Schedule::new(free, Times::from_maps([&map])?, Notes::default())?;
        let start = at.depth;
        at.depth += coincident.len();
        for entry in band.times().entries() {
            if !entry.levels().iter().all(is_form) {
                return Err(NOT_A_FORM);
            }
            let levels = at.levels.entry(entry.space().clone()).or_default();
            levels.extend_from_slice(entry.levels());
            levels.resize(at.depth, constant(0, false));
        }
        let (path, levels) = (at.path.clone(), start..at.depth);
        let band = Band { path: path.clone(), levels, permutable, coincident };
        if self.proofs.is_some() && (permutable || band.coincident.contains(&true)) {
            self.claims.push(band.clone());
        }
        self.notes.bands.push(band);
        if !option.is_empty() {
            let prefix = functions(&at.active, at.entries()?, at.depth)?;
            let options = vec![option.to_owned()];
            self.notes.anchors.push(Anchor { path, depth: at.depth, options, prefix });
        }
        Ok(())
    }

    fn children(&mut self, input: &mut Lines<'_>, at: &Place, unordered: bool) -> Result<()> {
        let count = field(input)?.parse::<usize>().map_err(invalid)?;
        if count < 2 {
            return Err(invalid("expected at least two schedule children"));
        }
        let mut remaining = self.current.as_ref().map(|_| at.active.clone());
        for index in 0..count {
            if field(input)? != "filter" {
                return Err(invalid("ISL branch without a filter"));
            }
            let filter = field(input)?.parse::<Set>()?.intersection(&at.active)?;
            if filter.spaces().next().is_none() {
                return Err(invalid("filter needs spaces from the active domain"));
            }
            // Domain changes can hide gaps and overlaps from the final partition check.
            if let Some(rest) = &mut remaining {
                if !filter.is_subset(rest)? {
                    return Err(invalid("overlapping filters"));
                }
                *rest = rest.difference(&filter)?;
            }
            self.node(input, at.child(index, filter, unordered))?;
        }
        if let Some(rest) = remaining
            && !rest.is_empty()?
        {
            return Err(invalid("filters omit active instances"));
        }
        Ok(())
    }
}

/// Check the root domain, branch partitions, annotations and all original rules.
/// A set contributes no sibling order. Domain order breaks ties in one execution.
pub fn import(problem: &Problem, text: &str) -> Result<Schedule> {
    let source = isl("decode", text)?;
    let mut input = source.lines();
    domain(problem, &mut input)?;
    Decoder::default().finish(problem, &mut input)
}

fn domain(problem: &Problem, input: &mut Lines<'_>) -> Result<()> {
    match field(input)? {
        "domain" => {}
        "extension" => return Err(Error::Unsupported("ISL extension requires inserted effects")),
        _ => return Err(invalid("expected a domain root")),
    }
    let domain: Set = field(input)?.parse()?;
    if !domain.is_equal(problem.domain())? {
        return Err(invalid("domain differs from the original problem"));
    }
    Ok(())
}

impl Decoder {
    fn checking(root: Set) -> Self {
        Self { root: Some(root), proofs: Some(vec![]), ..Self::default() }
    }

    fn into_proofs(self, after_change: Option<&Schedule>) -> Result<Vec<Proof>> {
        if let Some(schedule) = after_change
            && !self.claims.is_empty()
        {
            // Lifted rules can invalidate claims proved for the occurrences alone.
            let notes = Notes { bands: self.claims, ..Notes::default() };
            Schedule::new(schedule.problem().clone(), schedule.times().clone(), notes)?;
        }
        Ok(self.proofs.expect("checked decoder"))
    }

    fn finish(&mut self, problem: &Problem, input: &mut Lines<'_>) -> Result<Schedule> {
        let root = Place {
            active: self.current.as_ref().unwrap_or(problem.domain()).clone(),
            levels: BTreeMap::new(),
            depth: 0,
            branches: vec![],
            path: vec![],
        };
        self.node(input, root)?;
        if input.next().is_some() {
            return Err(invalid("trailing schedule nodes"));
        }
        Schedule::new(
            problem.clone(),
            Times::new(std::mem::take(&mut self.entries))?,
            std::mem::take(&mut self.notes),
        )
    }
}

fn quote(value: &str) -> Result<String> {
    if value.contains(['"', '\\']) || value.chars().any(char::is_control) {
        return Err(Error::Unsupported("escapes in ISL schedule fields"));
    }
    Ok(format!("\"{value}\""))
}

/// An entry with its path and instances.
type Member<'a> = (Vec<usize>, Set, &'a Entry);

/// The marks and anchors that no node holds yet, with the parts that all nodes read.
struct Encoder<'a> {
    members: Vec<Member<'a>>,
    bands: Vec<Band>,
    marks: Vec<&'a Mark>,
    anchors: Vec<&'a Anchor>,
    proofs: Vec<&'a Proof>,
}

impl Encoder<'_> {
    /// The child field for the levels from `start` on below `path`.
    fn node(&mut self, path: &[usize], start: usize) -> Result<String> {
        let below = self.members.iter().filter(|(place, ..)| place.starts_with(path));
        let members: Vec<_> = below.cloned().collect();
        let Some(&(.., first)) = members.first() else { return Ok(String::new()) };
        let next = |entry: &Entry| entry.branches().get(path.len()).copied();
        let branch = next(first);
        let end = branch.unwrap_or(first.tail());
        for (.., entry) in &members {
            if next(entry) != branch || (branch.is_none() && entry.tail() != end) {
                return Err(Error::Unsupported("an ISL node needs its next branch at one level"));
            }
        }

        let bands = self.bands.iter().filter(|band| band.path == path);
        let mut cuts: BTreeSet<_> =
            bands.flat_map(|band| [band.levels.start, band.levels.end]).collect();
        cuts.extend(self.marks.iter().filter(|mark| mark.path == path).map(|mark| mark.depth));
        cuts.extend(self.anchors.iter().filter(|a| a.path == path).map(|a| a.depth));
        cuts.extend(self.proofs.iter().filter(|proof| proof.path == path).map(|proof| proof.depth));
        cuts.retain(|cut| (start..end).contains(cut));
        cuts.insert(end);
        let mut nodes = Vec::new();
        let mut from = start;
        for cut in cuts {
            if from < cut {
                nodes.push(self.band(path, &members, from..cut)?);
            }
            self.proofs.retain(|proof| {
                let here = proof.path == path && proof.depth == cut;
                if here {
                    nodes.push(proof.body.clone());
                }
                !here
            });
            let marks = std::mem::take(&mut self.marks).into_iter();
            let (here, rest): (Vec<_>, _) =
                marks.partition(|mark| mark.path == path && mark.depth == cut);
            self.marks = rest;
            for mark in here {
                nodes.push(format!("mark: {}", quote(&mark.name)?));
            }
            from = cut;
        }

        if let Some(at) = branch {
            let unordered = first.levels()[at].unordered;
            if members.iter().any(|(.., entry)| entry.levels()[at].unordered != unordered) {
                return Err(LOOSE);
            }
            let kind = if unordered { "set" } else { "sequence" };
            let mut filters = BTreeMap::<usize, Set>::new();
            for (place, active, _) in &members {
                let filter = filters.entry(place[path.len()]).or_default();
                *filter = filter.union(active);
            }
            let mut children = Vec::new();
            for (child, filter) in filters {
                let mut filter = filter;
                for projection in self.projections() {
                    filter = projection.image(&filter)?;
                }
                let filter = quote(&filter.to_string())?;
                let child = self.node(&[path, &[child]].concat(), at + 1)?;
                children.push(format!("{{ filter: {filter}{child} }}"));
            }
            nodes.push(format!("{kind}: [ {} ]", children.join(", ")));
        } else {
            // The levels that only break ties follow as a band without claims.
            let width = members.iter().map(|(.., entry)| entry.levels().len()).max();
            if let Some(width) = width.filter(|&width| end < width) {
                nodes.push(self.band(path, &members, end..width)?);
            }
        }
        let nest = |child: String, node: &String| format!(", child: {{ {node}{child} }}");
        Ok(nodes.iter().rev().fold(String::new(), nest))
    }

    // Pending changes are below this node or in unvisited siblings, where
    // their projection acts as the identity on this node's instances.
    fn projections(&self) -> impl Iterator<Item = &Relation> {
        self.proofs.iter().rev().filter_map(|p| p.projection())
    }

    fn band(
        &mut self,
        path: &[usize],
        members: &[Member<'_>],
        levels: Range<usize>,
    ) -> Result<String> {
        let mut map = band_map(members, &levels)?;
        for projection in self.projections() {
            map = projection.reverse().then(&map)?;
        }
        let function = isl("band", &map.to_string())?;
        let noted = self.bands.iter().find(|band| {
            let Range { start, end } = band.levels;
            band.path == path && start <= levels.start && levels.end <= end
        });
        let permutable = noted.is_some_and(|band| band.permutable);
        let claimed = |level| noted.is_some_and(|band| band.coincident[level - band.levels.start]);
        let coincident: Vec<_> = levels.clone().map(|level| u8::from(claimed(level))).collect();

        let anchors = std::mem::take(&mut self.anchors).into_iter();
        let (here, rest): (Vec<_>, _) =
            anchors.partition(|anchor| anchor.path == path && anchor.depth == levels.end);
        self.anchors = rest;
        let options: Vec<_> = here.iter().flat_map(|anchor| &anchor.options).collect();
        let options = match options.as_slice() {
            [] => String::new(),
            [set] => format!(", options: {}", quote(set)?),
            _ => return Err(Error::Unsupported("expected one ISL AST option union set")),
        };
        Ok(format!(
            "schedule: {}, permutable: {}, coincident: {coincident:?}{options}",
            quote(&function)?,
            u8::from(permutable),
        ))
    }
}

/// The values of `levels`. A statement with one form there has it at all coordinates.
fn band_map(members: &[Member<'_>], levels: &Range<usize>) -> Result<Relation> {
    let mut parts = BTreeMap::<(&Space, Vec<Level>), Set>::new();
    for (_, active, entry) in members {
        let level = |at| entry.levels().get(at).cloned().unwrap_or_else(|| constant(0, false));
        let forms: Vec<_> = levels.clone().map(level).collect();
        if !forms.iter().all(is_form) {
            return Err(NOT_A_FORM);
        }
        if forms.iter().any(|level| level.unordered) {
            return Err(LOOSE);
        }
        let part = parts.entry((entry.space(), forms)).or_default();
        *part = part.union(active);
    }
    let spaces: BTreeSet<_> = parts.keys().map(|&(space, _)| space).collect();
    let single = spaces.len() == parts.len();
    let mut maps = Vec::new();
    for ((space, forms), mut active) in parts {
        if single {
            let axes = axes(space.arity()).join(",");
            active = format!("{{ {}[{axes}] }}", space.name()).parse()?;
        }
        let width = levels.len();
        let entry = Entry::new(space.clone(), &active, forms, vec![], width)?;
        maps.push(functions(&active, vec![entry], width)?);
    }
    Ok(Relation::union_all(&maps))
}

/// Write a checked schedule with the claims that hold. The levels that break ties become a band.
pub fn export(schedule: &Schedule) -> Result<String> {
    if schedule.has_effects()
        || schedule.notes().anchors.iter().any(|anchor| anchor.options.is_empty())
    {
        return Err(Error::Unsupported(
            "use the executable tree to preserve checked effects or prefix conditions",
        ));
    }
    encode(schedule, schedule.problem().domain(), &[])
}

fn encode(schedule: &Schedule, domain: &Set, proofs: &[Proof]) -> Result<String> {
    let notes = schedule.notes();
    let members = schedule.times().entries().map(|entry| (entry.path(), entry.active(), entry));
    let mut tree = Encoder {
        members: members.collect(),
        proofs: proofs.iter().collect(),
        bands: schedule.bands()?,
        marks: notes.marks.iter().collect(),
        anchors: notes.anchors.iter().filter(|anchor| !anchor.options.is_empty()).collect(),
    };
    let domain = quote(&domain.to_string())?;
    let child = tree.node(&[], 0)?;
    if !tree.marks.is_empty() || !tree.anchors.is_empty() || !tree.proofs.is_empty() {
        return Err(Error::Unsupported("a mark, condition or option outside its group"));
    }
    canonical(&format!("{{ domain: {domain}{child} }}"))
}
