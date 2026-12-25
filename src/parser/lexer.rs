//! Words with their positions, and the one spelling rule of names. A name that is not an
//! identifier is quoted as a JSON string.
use crate::{Error, Name, Result, invalid};
use std::borrow::Cow;
use std::fmt::Display;
use std::ops::Range;

/// The words of one part of a text. An error gives the line and column in the whole text.
#[derive(Clone, Default)]
pub(crate) struct Tokens<'a> {
    text: &'a str,
    words: Vec<&'a str>,
    /// The byte offset of each word.
    starts: Vec<usize>,
    end: usize,
    /// The word that names the definition around this part, or nothing.
    owner: &'a str,
}

/// Read the words of `text[part]`.
pub(crate) fn tokens(text: &str, part: Range<usize>) -> Result<Tokens<'_>> {
    crate::runtime::charge_many(crate::Work::Parse, part.len().div_ceil(64))?;
    let end = part.end;
    let mut tokens = Tokens { text, end, ..Tokens::default() };
    let mut rest = &text[part];
    loop {
        rest = rest.trim_start();
        let Some(first) = rest.chars().next() else { return Ok(tokens) };
        let start = end - rest.len();
        let mut n = first.len_utf8();
        if let Some(op) =
            ["<<=", ">>=", "<<", ">>", "->", "<=", ">=", "!=", "==", "//", "&&", "||", "~!"]
                .into_iter()
                .find(|op| rest.starts_with(op))
        {
            n = op.len();
        } else if first.is_ascii_digit() {
            n = rest.bytes().take_while(u8::is_ascii_digit).count();
        } else if starts_identifier(rest) {
            n = rest.chars().take_while(|&c| name_character(c)).count();
        } else if first == '"' {
            n = quoted(rest).ok_or_else(|| locate(text, start, "unterminated name"))?;
        }
        tokens.push(&rest[..n], start);
        rest = &rest[n..];
        if first.is_ascii_digit() && starts_identifier(rest) {
            tokens.push("*", start + n);
        }
    }
}

impl<'a> Tokens<'a> {
    fn push(&mut self, word: &'a str, start: usize) {
        self.words.push(word);
        self.starts.push(start);
    }

    /// Name the definition that these words belong to in every error.
    pub(crate) fn of(self, owner: &'a str) -> Self {
        Self { owner, ..self }
    }

    pub(crate) fn words(&self) -> &[&'a str] {
        &self.words
    }

    pub(crate) fn replace(&mut self, index: usize, word: &'a str) {
        self.words[index] = word;
    }

    /// The words `parameters -> { self }`.
    pub(crate) fn declaring(self, parameters: &Self) -> Self {
        let mut all = parameters.clone();
        let start = self.starts.first().copied().unwrap_or(self.end);
        all.push("->", start);
        all.push("{", start);
        all.words.extend(self.words);
        all.starts.extend(self.starts);
        all.push("}", self.end);
        Self { end: self.end, owner: self.owner, ..all }
    }

    /// An error at word `index`, or at the end of the text past the last word.
    pub(crate) fn error(&self, index: usize, message: impl Display) -> Error {
        let start = self.starts.get(index).copied().unwrap_or(self.end);
        if self.owner.is_empty() {
            return locate(self.text, start, message);
        }
        locate(self.text, start, format!("{message} in {}", self.owner))
    }
}

/// Split a line `name = body` of `text` into the word of the name and the place of the body.
/// A name without quotes is all the text before the first `=`.
pub(crate) fn definition(text: &str, line: Range<usize>) -> Result<(&str, Range<usize>)> {
    let source = &text[line.clone()];
    let skip = if source.starts_with('"') { quoted(source).unwrap_or(0) } else { 0 };
    let Some(equal) = source[skip..].find('=').map(|i| skip + i) else {
        return Err(locate(text, line.start, "expected name = expression"));
    };
    let name = source[..equal].trim();
    if spelling(name).is_err() {
        return Err(locate(text, line.start, format!("invalid quoted name {name}")));
    }
    Ok((name, line.start + equal + 1..line.end))
}

fn locate(text: &str, offset: usize, message: impl Display) -> Error {
    let before = &text[..offset];
    let line = before.matches('\n').count() + 1;
    let column = before.chars().rev().take_while(|&c| c != '\n').count() + 1;
    invalid(format!("line {line}, column {column}: {message}"))
}

/// The length of the quoted name that starts `text`.
fn quoted(text: &str) -> Option<usize> {
    let mut escaped = false;
    for (i, c) in text.char_indices().skip(1) {
        match c {
            _ if escaped => escaped = false,
            '\\' => escaped = true,
            '"' => return Some(i + 1),
            _ => (),
        }
    }
    None
}

/// The name that a word spells.
pub(crate) fn spelling(word: &str) -> Result<Cow<'_, str>> {
    if !word.starts_with('"') {
        return Ok(Cow::Borrowed(word));
    }
    match serde_json::from_str::<String>(word) {
        Ok(name) if !name.is_empty() => Ok(Cow::Owned(name)),
        _ => Err(invalid(format!("invalid quoted name {word}"))),
    }
}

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

fn name_character(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '\'')
}

fn starts_identifier(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
}

/// Whether a word can name a tuple.
pub(super) fn identifier(word: &str) -> bool {
    starts_identifier(word) && word.chars().all(name_character)
}

fn valid_name(word: &str) -> bool {
    identifier(word)
        && ![
            "nan", "infty", "infinity", "true", "false", "and", "or", "not", "exists", "implies",
            "floord", "ceild", "mod", "floor", "ceil", "min", "max",
        ]
        .iter()
        .any(|keyword| word.eq_ignore_ascii_case(keyword))
}

/// Whether a word names a parameter or a coordinate.
pub(super) fn is_name(word: &str) -> bool {
    valid_name(word) || word.starts_with('"')
}
