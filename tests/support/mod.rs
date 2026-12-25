//! Checks that the test crates share.
use icosa::{
    Error, Request, Result,
    algebra::{Key, Union},
    runtime::Limit,
};
use std::str::FromStr;

/// Check that `actual` holds exactly the points or pairs that `expected` describes.
#[track_caller]
pub(crate) fn same<K: Key>(actual: &Union<K>, expected: &str) -> Result<()>
where
    Union<K>: FromStr<Err = Error>,
{
    let equal = actual.is_equal(&expected.parse()?)?;
    assert!(equal, "expected {expected}, found {actual}");
    Ok(())
}

/// Check that a request of `units` work stops `query`, and return that request.
#[track_caller]
pub(crate) fn stops<T>(units: usize, query: impl FnOnce() -> Result<T>) -> Request {
    let request = Request::new(Some(units), None);
    let error = request.run(query).err();
    assert_eq!(error, Some(Error::Limit(Limit::Work)));
    request
}
