//! Named rules share the integer grammar with the ISL reader. Only the
//! outermost arrow in a rule has scheduling meaning.
use super::{Parser, lex};
use crate::{Problem, Relation, Result, Rule, invalid};
use std::str::FromStr;

fn rule(name: &str, text: &str) -> Result<Rule> {
    let mut depth = 0;
    let mut body = false;
    let mut kind = None;
    let mut tokens = lex(text)?;
    for token in &mut tokens {
        match *token {
            "{" => body = true,
            "[" => depth += 1,
            "]" => depth -= 1,
            op @ ("~!" | "~" | "->") if body && depth == 0 => {
                if kind.replace(op).is_some_and(|previous| op != previous) {
                    return Err(invalid("mixed rule operators"));
                }
                *token = "->";
            }
            _ => (),
        }
    }
    let pairs = Relation::parse_tokens(tokens)?;
    Ok(match kind {
        Some("~!") => Rule::align(name, pairs),
        Some("~") => Rule::near(name, pairs),
        Some("->") => Rule::before(name, pairs),
        _ => return Err(invalid("missing rule operator")),
    })
}

impl FromStr for Problem {
    type Err = crate::Error;
    fn from_str(text: &str) -> Result<Self> {
        let mut domain = None;
        let mut rules = Vec::new();
        let mut parameters = None;
        for line in text.lines().map(str::trim).filter(|s| !s.is_empty() && !s.starts_with('#')) {
            let (name, body) =
                line.split_once('=').ok_or_else(|| invalid("expected name = expression"))?;
            let name = name.trim();
            let body = body.trim();
            if name == "params" {
                if parameters.is_some() || domain.is_some() || !rules.is_empty() {
                    return Err(invalid("params must come first"));
                }
                let header = format!("{body} ->");
                let parser = Parser::new(lex(&header)?)?;
                if !parser.peek().is_empty() {
                    return Err(invalid("expected parameter list"));
                }
                parameters = Some(body);
                continue;
            }
            let expanded;
            let body = if let Some(params) = parameters {
                expanded = format!("{params} -> {{ {body} }}");
                &expanded
            } else {
                body
            };
            if name == "domain" {
                if domain.replace(body.parse()?).is_some() {
                    return Err(invalid("duplicate domain"));
                }
            } else {
                rules.push(rule(name, body)?);
            }
        }
        Self::new(domain.ok_or_else(|| invalid("missing domain"))?, rules)
    }
}
