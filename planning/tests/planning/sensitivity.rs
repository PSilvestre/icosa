use super::{Edit, compare, intervening};
use icosa::{Name, Point};
use icosa_planning::memory::Error;

#[test]
fn mirrored_and_reordered_preferences_keep_the_same_winner() -> Result<(), Error> {
    let base = compare(Edit::Base)?;
    assert_eq!(base.score, [0, 2]);
    assert_eq!(base.memory.peak_bytes(), 192);
    for edit in [Edit::Mirror, Edit::Reorder] {
        let run = compare(edit)?;
        assert_eq!(run.previous, Some(base.score));
        assert_eq!(run.score, base.score);
        assert_eq!(run.clock, base.clock);
        assert_eq!(run.cold[1], base.cold[1]);
        assert_eq!(run.memory.checked().plan(), base.memory.checked().plan());
    }
    Ok(())
}

#[test]
fn distinguish_a_better_score_from_an_invalidated_clock() -> Result<(), Error> {
    for (edit, previous, score, peak) in [
        (Edit::Weight, Some([0, 6]), [0, 4], 320),
        (Edit::Align, Some([1, 2]), [0, 4], 320),
        (Edit::Place, None, [0, 3], 256),
        (Edit::Bound, Some([0, 0]), [0, 0], 192),
    ] {
        let run = compare(edit)?;
        assert_eq!(run.previous, previous, "{edit:?}");
        assert_eq!(run.score, score, "{edit:?}");
        assert_eq!(run.memory.peak_bytes(), peak, "{edit:?}");
    }
    Ok(())
}

#[test]
fn ready_order_changes_work_and_live_bytes_at_equal_tick_cost() -> Result<(), Error> {
    for (edit, work, peak) in [(Edit::Base, 2, 192), (Edit::Tie, 4, 128)] {
        let run = compare(edit)?;
        assert_eq!(run.previous, Some(run.score));
        assert_eq!(run.warm[0], 0);
        let plan = run.memory.checked();
        let late = &plan.observations()[&Name::text("late")];
        assert_eq!(late.pair, (Point::new("P", [4]), Point::new("R", [0])));
        assert_eq!(late.gap, 2);
        assert_eq!(intervening(plan, late), work);
        assert_eq!(run.memory.peak_bytes(), peak);
    }
    Ok(())
}
