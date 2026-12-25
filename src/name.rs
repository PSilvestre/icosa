//! Names of tuple spaces and parameters, and the variables of a formula.
//!
//! A name is a number. A text name gets its number from a process-wide table, so the
//! number of a text name can differ between processes: order, print and serialize a text
//! name by its spelling.
//!
//! The table keeps every distinct spelling until the process ends. Nothing removes an
//! entry, because a `Name` is a plain copyable number that can outlive every set that used
//! it. A numeric name needs no entry, so a host that generates names uses those.
use crate::Int;
use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap};
use std::convert::Infallible;
use std::fmt;
use std::str::FromStr;
use std::sync::{OnceLock, PoisonError, RwLock};

/// The first number of a text name. Numeric names use the numbers below it.
const TEXT: u32 = 1 << 31;

/// The name of a tuple space or of a parameter.
///
/// Numeric names order by number, and before every text name. Text names order by
/// spelling, so the order of a set or a schedule never depends on the order of interning.
/// Comparing, hashing and copying a name never allocates. A numeric name compares faster, because
/// a text name needs its spelling.
///
/// Each distinct spelling passed to [`Name::text`] stays in memory for the life of the
/// process, about its length plus two table entries. A service that derives names from
/// its input, such as one statement name per compiled graph, grows without bound. Give
/// generated identifiers a [`Name::number`] and keep the spellings on the caller's side.
/// A number is safe wherever a name is: it prints and serializes as `n12` and parses back to
/// the same name. Numbers below `2^31 - 1` never collide with a text name.
///
/// ```
/// use icosa::Name;
/// let statement = Name::number(12);
/// assert_eq!(statement.to_string(), "n12");
/// assert_eq!(Name::text("n12"), statement);
/// assert_eq!(statement.as_number(), Some(12));
/// assert!(statement < Name::text("a"));
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Name(u32);

fn numbers() -> &'static RwLock<HashMap<&'static str, u32>> {
    static NUMBERS: OnceLock<RwLock<HashMap<&'static str, u32>>> = OnceLock::new();
    NUMBERS.get_or_init(RwLock::default)
}

type Chunk = OnceLock<Box<[OnceLock<&'static str>]>>;

/// The spelling of each text name. Chunk `k` holds the `2^k` spellings from index
/// `2^k - 1`, so a slot never moves and a comparison reads it without a lock.
static SPELLINGS: [Chunk; 32] = [const { OnceLock::new() }; 32];

fn slot(index: u32) -> (usize, usize) {
    let position = index + 1;
    let chunk = position.ilog2();
    (chunk as usize, (position - (1 << chunk)) as usize)
}

// A text name exists only after its slot is set.
fn spelling_at(index: u32) -> &'static str {
    let (chunk, offset) = slot(index);
    SPELLINGS[chunk].get().and_then(|slots| slots[offset].get().copied()).expect("interned name")
}

impl Name {
    pub const ANONYMOUS: Name = Name(0);

    /// A numeric name. It needs no table and no lock. `n` must be less than `2^31 - 1`.
    pub const fn number(n: u32) -> Name {
        assert!(n < TEXT - 1, "a numeric name must be less than 2^31 - 1");
        Name(n + 1)
    }

    /// The name with this spelling. The empty text is [`Name::ANONYMOUS`], and the printed
    /// form `n12` of a numeric name is that numeric name, so printed names parse back.
    /// Any other spelling is interned for the life of the process on its first use.
    pub fn text(text: &str) -> Name {
        if text.is_empty() {
            return Name::ANONYMOUS;
        }
        if let Some(n) = numeric(text) {
            return Name::number(n);
        }
        let known = numbers().read().unwrap_or_else(PoisonError::into_inner).get(text).copied();
        if let Some(index) = known {
            return Name(TEXT | index);
        }
        let mut numbers = numbers().write().unwrap_or_else(PoisonError::into_inner);
        if let Some(&index) = numbers.get(text) {
            return Name(TEXT | index);
        }
        let index =
            u32::try_from(numbers.len()).ok().filter(|&i| i < TEXT).expect("too many text names");
        let spelling: &'static str = Box::leak(Box::<str>::from(text));
        let (chunk, offset) = slot(index);
        let empty = || (0..1_usize << chunk).map(|_| OnceLock::new()).collect();
        // The write lock makes this the only writer of a slot that no name refers to yet.
        SPELLINGS[chunk].get_or_init(empty)[offset].get_or_init(|| spelling);
        numbers.insert(spelling, index);
        Name(TEXT | index)
    }

    pub fn as_number(self) -> Option<u32> {
        (self.0 != 0 && self.0 < TEXT).then(|| self.0 - 1)
    }
}

/// The number of the canonical spelling `n<digits>`, without a leading zero.
fn numeric(text: &str) -> Option<u32> {
    let digits = text.strip_prefix('n')?;
    let canonical = !digits.is_empty()
        && digits.bytes().all(|b| b.is_ascii_digit())
        && (digits == "0" || !digits.starts_with('0'));
    canonical.then(|| digits.parse().ok()).flatten().filter(|&n| n < TEXT - 1)
}

impl From<&str> for Name {
    fn from(text: &str) -> Self {
        Name::text(text)
    }
}

impl FromStr for Name {
    type Err = Infallible;
    fn from_str(text: &str) -> Result<Self, Infallible> {
        Ok(Name::text(text))
    }
}

impl Ord for Name {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.0 == other.0 {
            return Ordering::Equal;
        }
        if self.0 < TEXT || other.0 < TEXT {
            return self.0.cmp(&other.0);
        }
        spelling_at(self.0 - TEXT).cmp(spelling_at(other.0 - TEXT))
    }
}

impl PartialOrd for Name {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.as_number() {
            Some(n) => write!(f, "n{n}"),
            None if *self == Name::ANONYMOUS => Ok(()),
            None => f.write_str(spelling_at(self.0 - TEXT)),
        }
    }
}

impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl serde::Serialize for Name {
    fn serialize<S: serde::Serializer>(&self, out: S) -> std::result::Result<S::Ok, S::Error> {
        out.collect_str(self)
    }
}

impl<'de> serde::Deserialize<'de> for Name {
    fn deserialize<D: serde::Deserializer<'de>>(input: D) -> std::result::Result<Self, D::Error> {
        let text = <String as serde::Deserialize>::deserialize(input)?;
        text.parse().map_err(serde::de::Error::custom)
    }
}

/// A variable inside a formula. A local is existential and has the scope of one clause.
/// A temporary is a free variable that an operation adds and removes again.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Var {
    Input(u16),
    Output(u16),
    Local(u32),
    Temporary(u32),
    Parameter(Name),
}

impl Var {
    pub(crate) const fn is_local(self) -> bool {
        matches!(self, Var::Local(_))
    }
}

/// The printed form for diagnostics: `@i` input, `#i` output, `$i` local, `!i` temporary.
impl fmt::Display for Var {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Var::Input(i) => write!(f, "@{i}"),
            Var::Output(i) => write!(f, "#{i}"),
            Var::Local(i) => write!(f, "${i}"),
            Var::Temporary(i) => write!(f, "!{i}"),
            Var::Parameter(name) => write!(f, "{name}"),
        }
    }
}

/// Parameter values.
pub type Values = BTreeMap<Name, Int>;
/// Values of all variables.
pub(crate) type Assignment = BTreeMap<Var, Int>;

/// The word that a parameter or a coordinate reads back from.
pub(crate) fn parameter_word(name: Name) -> String {
    let text = name.to_string();
    if valid_name(&text) { text } else { quote(&text) }
}

/// The word that a tuple name reads back from. The bracket after it makes a keyword a name.
pub(crate) fn tuple_word(name: Name) -> String {
    let text = name.to_string();
    if identifier(&text) { text } else { quote(&text) }
}

fn quote(text: &str) -> String {
    serde_json::to_string(text).expect("a string has a JSON form")
}

pub(crate) fn name_character(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '\'')
}

pub(crate) fn starts_identifier(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
}

/// Whether a word can name a tuple.
pub(crate) fn identifier(word: &str) -> bool {
    starts_identifier(word) && word.chars().all(name_character)
}

/// Whether a word reads back as a parameter or a coordinate without quotes.
pub(crate) fn valid_name(word: &str) -> bool {
    identifier(word)
        && ![
            "nan", "infty", "infinity", "true", "false", "and", "or", "not", "exists", "implies",
            "floord", "ceild", "mod", "floor", "ceil", "min", "max",
        ]
        .iter()
        .any(|keyword| word.eq_ignore_ascii_case(keyword))
}
