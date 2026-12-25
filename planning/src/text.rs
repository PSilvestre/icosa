//! JSON rules of the files. Names and integers are text, and a repeated name is an error.
use crate::invalid;
use icosa::runtime::charge;
use icosa::{Name, Result, runtime::Work};
use serde::de::{DeserializeOwned, Deserializer, Error as _, MapAccess, Visitor};
use serde::{Deserialize, Serializer};
use std::collections::BTreeMap;
use std::marker::PhantomData;

/// Read a file. A stopped request returns its own error, also from inside the algebra text.
fn read<T: DeserializeOwned>(text: &str) -> Result<T> {
    serde_json::from_str(text).or_else(|error| {
        charge(Work::Traversal, 0)?;
        Err(invalid(format!("invalid file: {error}")))
    })
}

/// Read a file whose `format` must be `expected`, before its other fields.
pub(crate) fn read_format<T: DeserializeOwned>(text: &str, expected: u32) -> Result<T> {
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

/// Read a JSON object keyed by name. An empty or repeated name is an error.
pub(crate) fn named<'de, T: Deserialize<'de>, D: Deserializer<'de>>(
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

pub(crate) fn capacity<'de, D: Deserializer<'de>>(
    input: D,
) -> std::result::Result<Option<u128>, D::Error> {
    Option::<String>::deserialize(input)?.map(|s| s.parse().map_err(D::Error::custom)).transpose()
}

pub(crate) fn decimal<S: Serializer>(n: &u128, out: S) -> std::result::Result<S::Ok, S::Error> {
    out.collect_str(n)
}
