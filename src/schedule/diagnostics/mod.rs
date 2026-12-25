//! Explain failures in terms of the caller's scoped, named orders.
mod cycle;
use super::{DependenceWitness, Goals, Kind, Problem, Rule, Schedule, SharedCache, SharedOptions};
use crate::{Error, Int, Name, Point, Result, Values, invalid};
pub use cycle::{CycleAnalysis, CycleProof};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::sync::Arc;

/// What a [`Conflict`] proves.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConflictKind {
    /// A closed walk of required instance pairs at one parameter assignment.
    Cycle,
    /// No shared clock in the selected family works for all parameter assignments.
    Exhausted,
}

/// An inclusion-minimal set of required rules. Other minimal sets may exist.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Conflict {
    kind: ConflictKind,
    rules: Vec<Name>,
    witnesses: Vec<DependenceWitness>,
}

impl Conflict {
    pub fn kind(&self) -> ConflictKind {
        self.kind
    }

    /// Distinct names in declaration order.
    pub fn rules(&self) -> &[Name] {
        &self.rules
    }

    /// Cycle edges in traversal order, or one counterexample per exhausted core rule.
    /// Counterexamples can come from different parameter assignments.
    pub fn witnesses(&self) -> &[DependenceWitness] {
        &self.witnesses
    }

    /// Graphviz reduced dependence graph. Show one example per named
    /// statement edge. A back edge alone does not establish an instance cycle.
    pub fn dot(&self) -> String {
        let mut graph = format!("digraph {:?} {{\n", self.kind);
        let mut shown = BTreeSet::new();
        for edge in &self.witnesses {
            let (before, after) = (edge.before.space.name(), edge.after.space.name());
            if !shown.insert((before, after, edge.rule)) {
                continue;
            }
            let mut label = format!("{}: {} -> {}", edge.rule, edge.before, edge.after);
            if !edge.parameters.is_empty() {
                write!(label, " at {:?}", edge.parameters).unwrap();
            }
            let (before, after) = (before.to_string(), after.to_string());
            writeln!(graph, "  {before:?} -> {after:?} [label={label:?}];").unwrap();
        }
        graph.push_str("}\n");
        graph
    }

    /// A system of recurrence equations for the witnessed orders. Each
    /// uninterpreted function takes its required predecessors as arguments.
    pub fn sre(&self) -> String {
        let mut inputs = BTreeMap::new();
        for edge in &self.witnesses {
            inputs.entry((&edge.parameters, &edge.after)).or_insert_with(Vec::new).push(edge);
        }
        let mut equations = String::new();
        for ((params, target), edges) in inputs {
            let args: Vec<_> = edges.iter().map(|e| e.before.to_string()).collect();
            let names: Vec<_> = edges.iter().map(|e| e.rule.to_string()).collect();
            let name = target.space.name();
            write!(equations, "{target} = f_{name}({})  // {names:?}", args.join(", ")).unwrap();
            if !params.is_empty() {
                write!(equations, " at {params:?}").unwrap();
            }
            equations.push('\n');
        }
        equations
    }
}

impl Problem {
    /// Try the original solve. On exhaustion, prefer a concrete cycle at
    /// `parameters`, otherwise explain why the symbolic clock family failed.
    /// `limit` caps instances and required pairs separately for the cycle check.
    /// Each solve respects `strategy.budget`. Use a request to cap all probes
    /// together. Limits and other errors never produce a partial conflict.
    pub fn diagnose(
        &self,
        strategy: &SharedOptions,
        parameters: &Values,
        limit: usize,
    ) -> Result<Option<Conflict>> {
        if !self.exhausted(strategy)? {
            return Ok(None);
        }
        if let Some(cycle) = self.diagnose_cycle(parameters, limit)? {
            return Ok(Some(cycle));
        }
        self.family_conflict(strategy).map(Some)
    }

    /// Diagnose only the symbolic shared-slope family, without enumerating
    /// instances or deciding whether any particular input contains a cycle.
    pub fn diagnose_family(&self, strategy: &SharedOptions) -> Result<Option<Conflict>> {
        if self.exhausted(strategy)? { self.family_conflict(strategy).map(Some) } else { Ok(None) }
    }

    fn exhausted(&self, strategy: &SharedOptions) -> Result<bool> {
        match self.shared(strategy) {
            Ok(_) => Ok(false),
            Err(Error::Exhausted) => Ok(true),
            Err(error) => Err(error),
        }
    }

    /// Explain a finite input independently of any clock family.
    pub fn diagnose_cycle(&self, parameters: &Values, limit: usize) -> Result<Option<Conflict>> {
        let Some(mut path) = self.find_cycle(parameters, limit)? else { return Ok(None) };
        // The first path already proves a conflict. A subset of its names
        // might give a different cycle, even when the path itself is simple.
        let names: BTreeSet<_> = path.iter().map(|(_, name, _)| name).collect();
        let mut core = self.orders(|rule| names.contains(&rule.name));
        core.reduce(|trial, _| {
            let Some(other) = trial.find_cycle(parameters, limit)? else { return Ok(false) };
            path = other;
            Ok(true)
        })?;
        let witnesses = path
            .into_iter()
            .map(|(before, rule, after)| {
                DependenceWitness::new(rule, (before, after, parameters.clone()))
            })
            .collect();
        Ok(Some(core.conflict(ConflictKind::Cycle, witnesses)))
    }

    fn find_cycle(&self, parameters: &Values, limit: usize) -> Result<Option<Path>> {
        match self.serialization(parameters, limit) {
            Ok(_) => Ok(None),
            Err(Error::Cycle(path)) => Ok(Some(path)),
            Err(error) => Err(error),
        }
    }

    fn family_conflict(&self, strategy: &SharedOptions) -> Result<Conflict> {
        // The original solve validated the objectives. Drop all of them,
        // including derived goals that could refer to a deleted hard rule.
        let family = SharedOptions { goals: Goals::new(), ..strategy.clone() };
        let mut core = self.orders(|_| true);
        let mut witnesses = Vec::new();
        let mut cache = SharedCache::default();
        core.reduce(|trial, removed| match trial.shared_clock_cached(&family, &mut cache) {
            Err(Error::Exhausted) => Ok(true),
            Err(error) => Err(error),
            Ok(schedule) => {
                witnesses.push(rejection(&schedule, removed)?);
                Ok(false)
            }
        })?;
        Ok(core.conflict(ConflictKind::Exhausted, witnesses))
    }

    /// The required rules that `keep` selects, on the same domain.
    fn orders(&self, keep: impl Fn(&Rule) -> bool) -> Self {
        let mut orders = self.clone();
        let rules = &mut Arc::make_mut(&mut orders.0).rules;
        rules.retain(|rule| rule.kind == Kind::Before && keep(rule));
        orders
    }

    // One pass suffices. A successful schedule without a rule stays legal
    // without that rule as later probes remove other obligations.
    fn reduce(&mut self, mut still_fails: impl FnMut(&Self, &Rule) -> Result<bool>) -> Result<()> {
        let mut index = 0;
        while index < self.rules().len() {
            let rule = Arc::make_mut(&mut self.0).rules.remove(index);
            if !still_fails(self, &rule)? {
                Arc::make_mut(&mut self.0).rules.insert(index, rule);
                index += 1;
            }
        }
        Ok(())
    }

    fn conflict(&self, kind: ConflictKind, witnesses: Vec<DependenceWitness>) -> Conflict {
        let rules = self.rules().iter().map(Rule::name).collect();
        Conflict { kind, rules, witnesses }
    }
}

/// The edges of a closed walk, each named by its rule.
type Path = Vec<(Point, Name, Point)>;

/// One pair of `removed` that the clock of `schedule` does not order.
fn rejection(schedule: &Schedule, removed: &Rule) -> Result<DependenceWitness> {
    let Some(edge) = schedule.times().counterexample(removed.pairs())? else {
        return Err(invalid("clock satisfies the supposedly exhausted rules"));
    };
    let pair = (edge.before, edge.after, edge.parameters);
    let edge = DependenceWitness::new(removed.name, pair);
    Ok(DependenceWitness { clock: schedule.clock(), ..edge })
}

/// The first reason to replace a previous shared clock after an edit.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum ClockChange {
    Retained,
    /// The statement list, allowed slopes or offset box changed.
    OutsideFamily,
    /// A required order no longer holds.
    Violation(Box<DependenceWitness>),
    /// The first strictly cheaper tier. A missing old cost denotes infinity.
    Improved {
        priority: u32,
        before: Option<Int>,
        after: Int,
    },
    /// The caller requested a different ready order at the same cost.
    TieOrder,
}

impl ClockChange {
    pub(super) fn improvement(
        old: super::search::Score,
        score: &super::search::Score,
    ) -> Result<Option<Self>> {
        use super::search::Cost;
        for (priority, (_, before)) in old {
            let (before, after) = match (before, &score[&priority].1) {
                (before, after) if before == *after => continue,
                (Cost::Infinite, Cost::Finite(after)) => (None, after),
                (Cost::Finite(before), Cost::Finite(after)) if before > *after => {
                    (Some(before), after)
                }
                _ => return Err(invalid("previous clock beats the computed optimum")),
            };
            return Ok(Some(Self::Improved { priority, before, after: after.clone() }));
        }
        Ok(None)
    }
}
