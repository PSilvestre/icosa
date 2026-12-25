//! Decode policy. Time starts at zero and the stopping tick counts.
use icosa::schedule::{Plan, Step};
use icosa::{Affine, Error, Int, Name, Point, Result, Schedule, Set, Values};

pub(super) struct Lane<'a> {
    schedule: &'a Schedule,
    params: Values,
    active: Set,
    limit: usize,
}

impl<'a> Lane<'a> {
    pub(super) fn new(schedule: &'a Schedule, params: Values, limit: usize) -> Result<Self> {
        // Compare D(T) and D(T+1) on exactly the same prefix, t < T.
        let prefix = schedule.instances_at(&"[T] -> { [t] : T>=1 and t<T }".parse()?)?;
        let next = schedule.instances_at(&"[T] -> { [t] : T>=2 and t<T-1 }".parse()?)?.substitute(
            Name::text("T"),
            &(Affine::parameter(Name::text("T")) + Affine::constant(1)),
        )?;
        let negative = schedule.instances_at(&"[T] -> { [t] : T>=1 and t<0 }".parse()?)?;
        if !negative.is_empty()? || !prefix.is_equal(&next)? {
            return Err(Error::Invalid("decoding requires stable nonnegative prefixes".into()));
        }
        if params.contains_key(&Name::text("T")) {
            return Err(Error::Invalid("decode length must be unknown".into()));
        }
        Ok(Self { schedule, params, active: "[T] -> { [T-1] }".parse()?, limit })
    }

    pub(super) fn advance(&mut self) -> Result<Vec<Point>> {
        let mut params = self.params.clone();
        *params.entry("T".into()).or_default() += 1;
        let mut plan = self.schedule.plan_at(&self.active, &params, self.limit)?;
        let events = match plan.0.pop() {
            Some(Step::Sequence(events)) => events,
            None => Vec::new(),
            Some(Step::Unordered(_)) => {
                return Err(Error::Invalid("expected ordered decode".into()));
            }
        };
        self.params = params;
        Ok(events)
    }

    pub(super) fn finish(self) -> Result<(Int, Plan)> {
        let length = self
            .params
            .get(&Name::text("T"))
            .ok_or_else(|| Error::Invalid("empty decode".into()))?;
        let tail = "[T] -> { [t] : t>=T }".parse()?;
        Ok((length.clone(), self.schedule.plan_at(&tail, &self.params, self.limit)?))
    }
}
