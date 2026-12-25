//! The text form of a problem. Rules share the grammar of relations, and only the outermost
//! arrow of a rule has scheduling meaning.
use super::{Kind, Problem, Rule};
use crate::parser::{Tokens, check_parameters, definition, spelling, tokens};
use crate::{Relation, Result, Set, invalid};
use std::ops::Range;
use std::str::FromStr;
use std::sync::Arc;

fn rule(name: &str, mut tokens: Tokens) -> Result<Rule> {
    let mut depth = 0;
    let mut body = false;
    let mut kind = None;
    for index in 0..tokens.words().len() {
        let word = tokens.words()[index];
        match word {
            "{" => body = true,
            "[" => depth += 1,
            "]" => depth -= 1,
            op @ ("~!" | "~" | "->") if body && depth == 0 => {
                if kind.replace(op).is_some_and(|previous| op != previous) {
                    return Err(tokens.error(index, "mixed rule operators"));
                }
                tokens.replace(index, "->");
            }
            _ => (),
        }
    }
    let kind = match kind {
        Some("~!") => Kind::Align,
        Some("~") => Kind::Near,
        Some(_) => Kind::Before,
        None => return Err(tokens.error(tokens.words().len(), "missing rule operator")),
    };
    let pairs = Arc::new(Relation::parse_tokens(tokens)?);
    Ok(Rule { name: name.into(), kind, pairs })
}

/// The place of each definition, without comments and blank lines.
fn definitions(text: &str) -> impl Iterator<Item = Range<usize>> {
    let mut end = 0;
    text.split_inclusive('\n').filter_map(move |line| {
        end += line.len();
        let start = end - line.trim_start().len();
        let line = line.trim();
        (!line.is_empty() && !line.starts_with('#')).then(|| start..start + line.len())
    })
}

impl FromStr for Problem {
    type Err = crate::Error;
    fn from_str(text: &str) -> Result<Self> {
        let mut parameters: Option<Tokens> = None;
        let mut domain = None;
        let mut rules = Vec::new();
        for line in definitions(text) {
            let (word, body) = definition(text, line)?;
            let mut body = tokens(text, body)?.of(word);
            if word == "params" {
                if parameters.is_some() || domain.is_some() || !rules.is_empty() {
                    return Err(body.error(0, "params must come first"));
                }
                check_parameters(body.clone())?;
                parameters = Some(body);
                continue;
            }
            if word == "domain" && domain.is_some() {
                return Err(body.error(0, "duplicate domain"));
            }
            if let Some(parameters) = &parameters {
                body = body.declaring(parameters);
            }
            if word == "domain" {
                domain = Some(Set::parse_tokens(body)?);
            } else {
                rules.push(rule(&spelling(word)?, body)?);
            }
        }
        Self::new(domain.ok_or_else(|| invalid("missing domain"))?, rules)
    }
}
