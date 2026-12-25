//! Existential variables, their floors and the executable pieces of sets and relations.
use super::{form, points, stops};
use icosa::Dim::{Input, Local};
use icosa::algebra::Index;
use icosa::{
    Affine, BasicPiece, Error, Int, Name, Piece, Point, Relation, Request, Result, Set, Space,
    Test, Values,
};

/// Evaluate a form from its public terms alone. A numerator that reads its own slot or a later
/// one has no value.
fn value(form: &Affine, input: &[Int], floors: &[Int], params: &Values) -> Int {
    Index::terms(form).fold(form.intercept().clone(), |sum, (index, k)| {
        let x = match index {
            Index::Coordinate(axis) => &input[usize::from(axis)],
            Index::Floor(slot) => &floors[usize::from(slot)],
            Index::Parameter(name) => &params[&name],
            Index::Outer(_) => panic!("a piece has no enclosing scope"),
        };
        sum + x * k
    })
}

/// The outputs at `input`, checked against an execution of the public forms.
fn execute(piece: &Piece, input: &[Int], params: &Values) -> Result<Option<Vec<Int>>> {
    let mut floors = Vec::new();
    for floor in piece.floors() {
        let numerator = value(&floor.numerator, input, &floors, params);
        let remainder = ((&numerator % &floor.divisor) + &floor.divisor) % &floor.divisor;
        floors.push((numerator - remainder) / &floor.divisor);
    }
    let zero = Int::from(0);
    let holds = piece.guards().iter().all(|guard| {
        let x = value(&guard.form, input, &floors, params);
        match &guard.test {
            Test::Nonnegative => x >= zero,
            Test::Equal => x == zero,
            Test::Unequal => x != zero,
            Test::Divisible(d, divides) => (&x % d == zero) == *divides,
        }
    });
    let outputs = piece.values().iter().map(|form| value(form, input, &floors, params));
    let expected: Option<Vec<_>> = holds.then(|| outputs.collect());
    let result = piece.evaluate(input, params)?;
    assert_eq!(result, expected, "{piece:?} at {input:?}");
    Ok(result)
}

/// Check which `A[i]` belong to a set, to its defined form and to its pieces.
fn check_members(set: &Set, member: impl Fn(i32) -> bool) -> Result<()> {
    let window = "{ A[i] : -40 <= i <= 40 }".parse()?;
    let expected: Vec<_> =
        (-40..=40).filter(|&i| member(i)).map(|i| Point::new("A", [i])).collect();
    let defined = set.define_locals()?;
    let mut rows = defined.basic_spaces().flat_map(|(_, rows)| rows);
    assert!(rows.all(|row| row.locals.iter().all(Option::is_some)), "{defined}");
    for form in [set, &defined] {
        let found = form.intersection(&window)?.points(&Values::new(), 81)?;
        assert_eq!(found, expected, "{form}");
    }
    let groups = set.explicit_pieces()?;
    let [(_, pieces)] = groups.as_slice() else { panic!("one tuple space") };
    for i in -40..=40 {
        let mut found = false;
        for piece in pieces {
            found |= execute(piece, &[i.into()], &Values::new())? == Some(vec![]);
        }
        assert_eq!(found, member(i), "{set} at {i}");
    }
    Ok(())
}

#[test]
fn a_local_without_an_integer_value_leaves_no_member() -> Result<()> {
    let half = BasicPiece {
        locals: vec![None],
        constraints: vec![(form(-1, &[(Local(0), 2)]), Test::Equal)],
    };
    for set in [
        points(0, [half.clone()])?,
        points(1, [half])?,
        "{ A[] : exists (x : 2*x = 1) }".parse()?,
        "{ A[i] : exists (x, y : 6*x + 10*y = 2*i + 1) }".parse()?,
    ] {
        assert!(set.is_empty()?, "{set}");
        assert!(set.define_locals()?.is_empty()?, "{set}");
        for (space, pieces) in set.explicit_pieces()? {
            for piece in pieces {
                let input = vec![Int::from(3); space.arity()];
                assert_eq!(execute(&piece, &input, &Values::new())?, None, "{set}");
            }
        }
    }
    let empty: Relation = "{ A[] -> B[] : exists (x : 2*x = 1) }".parse()?;
    assert!(empty.is_empty()? && empty.define_locals()?.is_empty()?);
    Ok(())
}

#[test]
fn an_even_domain_has_a_member_for_even_inputs_only() -> Result<()> {
    let even: Relation = "{ A[i] -> B[] : exists (x : 2*x = i) }".parse()?;
    let groups = even.explicit_pieces()?;
    for i in -4..=4 {
        let mut found = false;
        for piece in &groups[0].1 {
            found |= execute(piece, &[i.into()], &Values::new())? == Some(vec![]);
        }
        assert_eq!(found, i % 2 == 0, "{i}");
    }
    Ok(())
}

#[test]
fn free_locals_restrict_the_domain_to_their_lattice() -> Result<()> {
    let even = |i: i32| i % 2 == 0;
    for exclusion in ["", " and a != 0", " and a != b", " and a != 0 and b != 0 and a + b != 1"] {
        let text = format!("{{ A[i] : exists (a, b : i = 6*a + 10*b{exclusion}) }}");
        check_members(&text.parse()?, even)?;
    }
    check_members(&"{ A[i] : exists (a : i = 2*a and a != 3) }".parse()?, |i| even(i) && i != 6)
}

#[test]
fn bounded_locals_leave_exactly_the_occupied_fibers() -> Result<()> {
    let ceiling = |i: i32, d: i32| -(-i).div_euclid(d);
    check_members(&"{ A[i] : exists (x : i <= 3*x <= i + 1) }".parse()?, |i| {
        ceiling(i, 3) <= (i + 1).div_euclid(3)
    })?;
    check_members(&"{ A[i] : exists (x : i <= 3*x and 5*x <= i + 7) }".parse()?, |i| {
        ceiling(i, 3) <= (i + 7).div_euclid(5)
    })?;
    check_members(&"{ A[i] : exists (x, y : x >= 0 and y >= 0 and i = 3*x + 5*y) }".parse()?, |i| {
        i >= 0 && ![1, 2, 4, 7].contains(&i)
    })
}

#[test]
fn defining_locals_reports_an_exhausted_request() -> Result<()> {
    let set: Set = "{ A[i] : exists (x, y : x >= 0 and y >= 0 and i = 3*x + 5*y) }".parse()?;
    let define = || set.define_locals();
    let full = Request::default();
    let defined = full.run(define)?;
    assert!(defined.is_equal(&set)?);
    assert!(full.total() > 0);
    for units in [0, full.total() - 1] {
        stops(units, define);
        stops(units, || set.explicit_pieces());
    }
    assert_eq!(Request::new(Some(full.total()), None).run(define)?, defined);
    Ok(())
}

#[test]
fn a_second_output_can_read_the_floor_of_the_first() -> Result<()> {
    for text in [
        "[N] -> { S[i] -> T[x,y] : x = floor(i/3) and y = floor((i + 2*x + N)/5) and i != 4 }",
        "[N] -> { S[i] -> T[x,y] : 0 <= i - 3*x <= 2 and 0 <= i + 2*x + N - 5*y <= 4 and i != 4 }",
    ] {
        let map: Relation = text.parse()?;
        let groups = map.explicit_pieces()?;
        let [(_, pieces)] = groups.as_slice() else { panic!("one pair of spaces") };
        for n in [-7, 0, 4] {
            let params = Values::from([("N".into(), n.into())]);
            for i in -20_i32..=20 {
                let x = i.div_euclid(3);
                let y = (i + 2 * x + n).div_euclid(5);
                let mut found = Vec::new();
                for piece in pieces {
                    found.extend(execute(piece, &[i.into()], &params)?);
                }
                found.dedup();
                let expected = (i != 4).then(|| vec![Int::from(x), Int::from(y)]);
                assert_eq!(found, Vec::from_iter(expected), "{text} at {i}, {n}");
            }
        }
        let unbound = pieces[0].evaluate(&[1.into()], &Values::new());
        assert_eq!(unbound, Err(Error::Missing("N".into())));
    }
    Ok(())
}

#[test]
fn an_output_without_one_value_has_no_piece() -> Result<()> {
    for text in [
        "{ A[i] -> B[j] : i <= j <= i + 1 }",
        "{ A[i] -> B[x,y] : x = i }",
        "{ A[i] -> B[x,y] : x = floor(i/2) and x <= y <= x + 1 }",
    ] {
        let map: Relation = text.parse()?;
        assert!(matches!(map.explicit_pieces(), Err(Error::Unsupported(_))), "{text}");
    }
    Ok(())
}

#[test]
fn pieces_stay_with_their_spaces_and_input_arity() -> Result<()> {
    let map: Relation = "{ A[i] -> B[i]; A[i] -> C[i,-i]; A[i,j] -> B[i]; D[] -> B[0] : false;
        E[i] -> B[floor(i/2)] : i >= -3; E[i] -> B[floor(i/2)] : i <= 4 }"
        .parse()?;
    let groups = map.explicit_pieces()?;
    assert!(groups.iter().map(|(key, _)| *key).eq(map.basic_views().map(|(key, _)| key)));
    let find = |(from, n): (&str, usize), (to, m): (&str, usize)| -> Result<&[Piece]> {
        let key = (Space::tuple(from, n)?, Space::tuple(to, m)?);
        let group = groups.iter().find(|(pair, _)| **pair == key);
        Ok(group.expect("a declared pair of spaces").1.as_slice())
    };
    let params = Values::new();
    let run = |pieces: &[Piece], input: &[i32]| -> Result<Vec<Vec<Int>>> {
        let input: Vec<_> = input.iter().copied().map(Int::from).collect();
        let mut found = Vec::new();
        for piece in pieces {
            found.extend(execute(piece, &input, &params)?);
        }
        found.dedup();
        Ok(found)
    };
    assert_eq!(run(find(("A", 1), ("B", 1))?, &[3])?, [vec![Int::from(3)]]);
    assert_eq!(run(find(("A", 1), ("C", 2))?, &[3])?, [vec![Int::from(3), Int::from(-3)]]);
    assert_eq!(run(find(("A", 2), ("B", 1))?, &[3, 8])?, [vec![Int::from(3)]]);
    assert_eq!(find(("D", 0), ("B", 1))?, []);
    for i in -8..=8_i32 {
        assert_eq!(run(find(("E", 1), ("B", 1))?, &[i])?, [vec![Int::from(i.div_euclid(2))]]);
    }
    Ok(())
}

#[test]
fn a_piece_rejects_an_input_of_another_arity() -> Result<()> {
    let map: Relation = "{ A[i,j] -> B[i] }".parse()?;
    let unused = &map.explicit_pieces()?[0].1[0];
    for n in [0, 1, 3] {
        let result = unused.evaluate(&vec![Int::from(3); n], &Values::new());
        assert!(matches!(result, Err(Error::Invalid(_))), "{n}");
    }
    Ok(())
}

#[test]
fn every_index_survives_a_round_trip_through_a_form() {
    let name = Index::Parameter(Name::text("N"));
    for index in [Index::Coordinate(u16::MAX), Index::Floor(u16::MAX), Index::Outer(7), name] {
        let form = index.affine();
        assert!(Index::terms(&form).eq([(index, &Int::from(1))]), "{index:?}");
    }
}

#[test]
fn a_piece_reads_imported_locals_in_definition_order() -> Result<()> {
    // The second local halves the first, and the guard reads only the second.
    let piece = BasicPiece {
        locals: vec![
            Some((form(1, &[(Input(0), 1)]), 3.into())),
            Some((form(0, &[(Local(0), 1), (Input(0), 1)]), 2.into())),
        ],
        constraints: vec![(form(-1, &[(Local(1), 1)]), Test::Divisible(4.into(), true))],
    };
    check_members(&points(1, [piece])?, |i| {
        ((i + 1).div_euclid(3) + i).div_euclid(2).rem_euclid(4) == 1
    })
}
