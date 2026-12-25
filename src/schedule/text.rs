//! Shared JSON rules. Names, integers and algebra are text, and a repeated name is an error.
use crate::{Result, invalid, runtime};
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

/// Read a file. A stopped request returns its own error, also from inside the algebra text.
pub(super) fn read<T: DeserializeOwned>(text: &str) -> Result<T> {
    serde_json::from_str(text).or_else(|error| {
        runtime::check()?;
        Err(invalid(format!("invalid file: {error}")))
    })
}

/// Read a file whose `format` must be `expected`, before its other fields.
pub(super) fn read_format<T: DeserializeOwned>(text: &str, expected: u32) -> Result<T> {
    #[derive(Deserialize)]
    struct Header {
        format: u32,
    }
    let Header { format } = read(text)?;
    if format != expected {
        let found = format!("the file has format {format}, this version reads format {expected}");
        return Err(invalid(found));
    }
    read(text)
}

pub(super) fn write(file: &impl Serialize) -> Result<String> {
    serde_json::to_string_pretty(file).map_err(|error| invalid(error.to_string()))
}
