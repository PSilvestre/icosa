//! Conditions are obligations on reachable prefixes. Occurrences need frozen effects.
use super::{Anchor, Band, Decoder, Notes, Place, domain, encode, field, invalid, isl, quote};
use icosa::{Dependences, Edit, Error, Problem, Relation, Result, Rewrite, Schedule, Set};
use std::str::Lines;

pub(super) struct Checks {
    /// Every instance of the import, with those of each stage.
    root: Set,
    /// The occurrences after the changes so far. `None` if the domain cannot change.
    pub(super) current: Option<Set>,
    /// The bands that claim more than their times.
    pub(super) claims: Vec<Band>,
    proofs: Vec<Proof>,
}

impl Checks {
    fn new(root: Set, current: Option<Set>) -> Self {
        Self { root, current, claims: vec![], proofs: vec![] }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Proof {
    pub(super) path: Vec<usize>,
    pub(super) depth: usize,
    pub(super) body: String,
    change: Option<Change>,
}

/// A checked occurrence schedule together with the ISL nodes that justify its domain.
#[derive(Clone, Debug)]
pub struct Executable {
    schedule: Schedule,
    domain: Set,
    proofs: Vec<Proof>,
}

impl Executable {
    /// Lower this schedule using the statements of the occurrence problem.
    pub fn schedule(&self) -> &Schedule {
        &self.schedule
    }

    /// Edit under the same proofs. A condition stays on exactly its original instances.
    pub fn edit(&self, edits: &[Edit]) -> Result<Self> {
        let schedule = self.schedule.edit(edits)?;
        for proof in &self.proofs {
            if !schedule.filter(&proof.path)?.is_equal(&self.schedule.filter(&proof.path)?)? {
                return Err(invalid("edit changes the scope of a checked ISL node"));
            }
        }
        Ok(Self { schedule, domain: self.domain.clone(), proofs: self.proofs.clone() })
    }

    /// Write the original domain, the checked nodes and the current occurrence schedule.
    pub fn export(&self) -> Result<String> {
        encode(&self.schedule, &self.domain, &self.proofs)
    }
}

impl Decoder {
    pub(super) fn prove(&mut self, at: &Place, kind: &str, input: &mut Lines<'_>) -> Result<()> {
        let Some(checks) = &mut self.checks else {
            return Err(Error::Unsupported(if kind == "context" {
                "ISL context constrains the active prefix"
            } else {
                "ISL guard requires a checked prefix"
            }));
        };
        let text = field(input)?;
        let condition = text.parse::<Set>()?;
        let prefix = at.prefix()?;
        let holds = if kind == "context" || at.depth == 0 {
            checks.root.is_subset(&checks.root.assuming(&condition)?)?
        } else if condition.spaces().all(|s| s.arity() == 0) {
            at.active.is_subset(&at.active.assuming(&condition)?)?
        } else {
            at.visible_prefix(&prefix)?.range()?.is_subset(&condition)?
        };
        if !holds {
            return Err(invalid(format!("{kind} excludes a reachable prefix")));
        }
        self.notes.anchors.push(Anchor {
            path: at.path.clone(),
            depth: at.depth,
            options: vec![],
            prefix,
        });
        checks.proofs.push(Proof {
            path: at.path.clone(),
            depth: at.depth,
            change: None,
            body: format!("{kind}: {}", quote(text)?),
        });
        Ok(())
    }
}

/// Prove contexts and guards on the original domain. For a change of domain,
/// supply the checked effects to [`import_staged`].
pub fn import_checked(problem: &Problem, text: &str) -> Result<Executable> {
    let source = isl("decode", text)?;
    let mut input = source.lines();
    domain(problem, &mut input)?;
    let domain = problem.domain().clone();
    let (schedule, checks) = decode(problem, &mut input, Checks::new(domain.clone(), None))?;
    Ok(Executable { schedule, domain, proofs: checks.proofs })
}

#[derive(Clone, Debug)]
struct Change {
    projection: Relation,
    placement: Option<Relation>,
}

impl Proof {
    pub(super) fn projection(&self) -> Option<&Relation> {
        self.change.as_ref().map(|change| &change.projection)
    }
}

impl Place {
    fn rebase(&mut self, active: Set, prefix: &Relation) -> Result<()> {
        let mut levels = std::collections::BTreeMap::new();
        if self.depth > 0 {
            for entry in icosa::Times::from_maps([prefix])?.entries() {
                let mut values = entry.levels().to_vec();
                if values.len() != self.depth || !values.iter().all(super::is_form) {
                    return Err(super::NOT_A_FORM);
                }
                for &branch in &self.branches {
                    let parent = self
                        .levels
                        .values()
                        .find_map(|v| v.get(branch))
                        .ok_or_else(|| invalid("missing parent branch"))?;
                    values[branch] = parent.clone();
                }
                levels.insert(entry.space().clone(), values);
            }
        }
        self.active = active;
        self.levels = levels;
        Ok(())
    }

    // ISL counts only band members. Icosa also records branch positions.
    fn visible_prefix(&self, prefix: &Relation) -> Result<Relation> {
        let axes = super::axes(self.depth);
        let visible: Vec<_> = axes
            .iter()
            .enumerate()
            .filter(|(i, _)| !self.branches.contains(i))
            .map(|(_, x)| x.as_str())
            .collect();
        format!("{{ [{}] -> [{}] }}", axes.join(","), visible.join(","))
            .parse::<Relation>()?
            .restrict_domain(&prefix.range()?)
    }

    fn placement(&self, prefix: &Relation, raw: &str) -> Result<Relation> {
        let map = raw.parse::<Relation>()?;
        if self.depth == 0 {
            if !map.domain()?.is_subset(&"{ [] }".parse()?)? {
                return Err(invalid("a root extension needs an empty prefix"));
            }
            return Ok(map);
        }
        let strip = self.visible_prefix(prefix)?;
        if !map.domain()?.is_subset(&strip.range()?)? {
            return Err(invalid("extension uses an unreachable prefix"));
        }
        strip.then(&map)
    }
}

impl Decoder {
    pub(super) fn change(
        &mut self,
        at: &mut Place,
        kind: &str,
        input: &mut Lines<'_>,
    ) -> Result<()> {
        let Some(Checks { current: Some(domain), proofs, .. }) = &mut self.checks else {
            return Err(Error::Unsupported(if kind == "expansion" {
                "ISL expansion requires occurrence effects"
            } else {
                "ISL extension requires inserted effects"
            }));
        };
        let outside = domain.difference(&at.active)?;
        let prefix = at.prefix()?;
        let raw = field(input)?;
        let (body, active, prefix, change) = if kind == "expansion" {
            let contraction = field(input)?.parse::<Relation>()?;
            let expansion = field(input)?;
            let relation = expansion.parse::<Relation>()?.restrict_domain(&at.active)?;
            let active = relation.range()?;
            let map = contraction.restrict_domain(&active)?;
            if !map.reverse().is_equal(&relation)? || !relation.domain()?.is_equal(&at.active)? {
                return Err(invalid("expansion and contraction disagree on reachable instances"));
            }
            let projection = map.union(&outside.identity()?);
            for anchor in &mut self.notes.anchors {
                anchor.prefix = projection.then(&anchor.prefix)?;
            }
            let body = format!("contraction: {}, expansion: {}", quote(raw)?, quote(expansion)?);
            (body, active, map.then(&prefix)?, Change { projection, placement: None })
        } else {
            let placement = at.placement(&prefix, raw)?;
            let active = at.active.union(&placement.range()?);
            let prefix = prefix.union(&placement.reverse());
            let change = Change { projection: domain.identity()?, placement: Some(placement) };
            (format!("extension: {}", quote(raw)?), active, prefix, change)
        };
        if !active.intersection(&outside)?.is_empty()? {
            return Err(invalid("domain change overlaps another branch"));
        }
        *domain = outside.union(&active);
        at.rebase(active, &prefix)?;
        self.notes.anchors.push(Anchor {
            path: at.path.clone(),
            depth: at.depth,
            options: vec![],
            prefix,
        });
        proofs.push(Proof { path: at.path.clone(), depth: at.depth, body, change: Some(change) });
        Ok(())
    }
}

fn decode(problem: &Problem, input: &mut Lines<'_>, checks: Checks) -> Result<(Schedule, Checks)> {
    let mut decoder = Decoder { checks: Some(checks), ..Decoder::default() };
    let schedule = decoder.finish(problem, input)?;
    Ok((schedule, decoder.checks.expect("the decoder keeps its checks")))
}

/// Import a tree with expansions and extensions at any depth. Bind the effects of `original`
/// first.
///
/// `intermediate` has the whole schedule and the direct effects after each change of the domain
/// but the last, in preorder. For the last change the tree supplies the schedule.
pub fn import_staged(
    original: &Schedule,
    text: &str,
    intermediate: &[(&Schedule, &Dependences)],
    occurrences: &Problem,
    effects: &Dependences,
) -> Result<Executable> {
    let source = isl("decode", text)?;
    let mut input = source.lines();
    domain(original.problem(), &mut input)?;
    let domain = original.problem().domain();
    let domains = intermediate.iter().map(|(s, _)| s.problem().domain());
    let root = Set::union_all(domains.chain([domain, occurrences.domain()]));
    let checks = Checks::new(root, Some(domain.clone()));
    let (candidate, checks) = decode(occurrences, &mut input, checks)?;
    let mut stages =
        intermediate.iter().map(|(s, e)| ((*s).clone(), *e)).chain([(candidate, effects)]);
    let mut schedule = original.clone();
    let mismatch = || invalid("expected one schedule and effects per domain change");
    for proof in &checks.proofs {
        let Some(change) = &proof.change else { continue };
        let (candidate, effects) = stages.next().ok_or_else(mismatch)?;
        let candidate = Box::new(candidate);
        let effects = Box::new(effects.clone());
        let edit = match &change.placement {
            None => Rewrite::Expand { candidate, contraction: change.projection.clone(), effects },
            Some(placement) => Rewrite::Extend {
                candidate,
                placement: placement.clone(),
                depth: proof.depth,
                effects,
            },
        };
        schedule = schedule.rewrite(&[edit])?;
    }
    if stages.next().is_some() {
        return Err(mismatch());
    }
    if !checks.claims.is_empty() {
        // Lifted rules can invalidate claims proved for the occurrences alone.
        let notes = Notes { bands: checks.claims, ..Notes::default() };
        Schedule::new(schedule.problem().clone(), schedule.times().clone(), notes)?;
    }
    Ok(Executable { schedule, domain: domain.clone(), proofs: checks.proofs })
}
