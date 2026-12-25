//! Shared JSON rules. Names, integers and algebra are text, and a repeated name is an error.
use crate::{Name, Result, invalid, runtime};
use serde::de::{DeserializeOwned, Deserializer, Error as _, MapAccess, Visitor};
use serde::{Deserialize, Serialize, Serializer};
use std::collections::BTreeMap;
use std::marker::PhantomData;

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

/// Read a JSON object keyed by name. An empty or repeated name is an error.
pub(super) fn named<'de, T: Deserialize<'de>, D: Deserializer<'de>>(
    input: D,
) -> std::result::Result<BTreeMap<Name, T>, D::Error> {
    struct Named<T>(PhantomData<T>);
    impl<'de, T: Deserialize<'de>> Visitor<'de> for Named<T> {
        type Value = BTreeMap<Name, T>;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("an object keyed by name")
        }
        fn visit_map<A: MapAccess<'de>>(
            self,
            mut entries: A,
        ) -> std::result::Result<Self::Value, A::Error> {
            let mut output = BTreeMap::new();
            while let Some((name, item)) = entries.next_entry::<Name, T>()? {
                if name == Name::ANONYMOUS || output.insert(name, item).is_some() {
                    return Err(A::Error::custom(format!("empty or repeated name '{name}'")));
                }
            }
            Ok(output)
        }
    }
    input.deserialize_map(Named(PhantomData))
}

pub(super) fn capacity<'de, D: Deserializer<'de>>(
    input: D,
) -> std::result::Result<Option<u128>, D::Error> {
    Option::<String>::deserialize(input)?.map(|s| s.parse().map_err(D::Error::custom)).transpose()
}

pub(super) fn decimal<S: Serializer>(n: &u128, out: S) -> std::result::Result<S::Ok, S::Error> {
    out.collect_str(n)
}
