//! C functions that a scan can call.

/// The name and the definition of each helper, after those that it calls.
const HELPERS: [(&str, &str); 13] = [
    (
        "icosa_term",
        "static inline int icosa_term(int64_t *sum, int64_t x, int64_t coefficient) {
    int64_t product;
    return __builtin_mul_overflow(x, coefficient, &product)
        || __builtin_add_overflow(*sum, product, sum);
}
",
    ),
    (
        "icosa_min",
        "static inline int64_t icosa_min(int64_t a, int64_t b) {
    return a < b ? a : b;
}
",
    ),
    (
        "icosa_max",
        "static inline int64_t icosa_max(int64_t a, int64_t b) {
    return a > b ? a : b;
}
",
    ),
    (
        "icosa_floor",
        "static inline int64_t icosa_floor(int64_t x, int64_t d) {
    return x / d - (x % d < 0);
}
",
    ),
    (
        "icosa_ceil",
        "static inline int64_t icosa_ceil(int64_t x, int64_t d) {
    return x / d + (x % d > 0);
}
",
    ),
    (
        "icosa_mod",
        "static inline int64_t icosa_mod(int64_t x, int64_t d) {
    int64_t r = x % d;
    return r < 0 ? r + d : r;
}
",
    ),
    (
        "icosa_delta",
        "/* The distance from lo to the next value that equals phase modulo step. */
static inline int64_t icosa_delta(int64_t lo, int64_t phase, int64_t step) {
    int64_t delta = icosa_mod(phase, step) - icosa_mod(lo, step);
    return delta < 0 ? delta + step : delta;
}
",
    ),
    (
        "icosa_first",
        "static inline int64_t icosa_first(int64_t lo, int64_t phase, int64_t step) {
    return lo + icosa_delta(lo, phase, step);
}
",
    ),
    (
        "icosa_span",
        "typedef struct {
    int64_t value, end, step;
    int active;
} icosa_span;
",
    ),
    (
        "icosa_start",
        "static inline icosa_span icosa_start(int64_t lo, int64_t hi, int64_t phase, int64_t step) {
    icosa_span span = {0, hi, step, 0};
    span.active = !__builtin_add_overflow(lo, icosa_delta(lo, phase, step), &span.value)
               && span.value <= hi;
    return span;
}
",
    ),
    (
        "icosa_next",
        "static inline int icosa_next(icosa_span *spans, size_t count, int64_t *value) {
    int found = 0;
    for (size_t i = 0; i < count; ++i) {
        if (spans[i].active && (!found || spans[i].value < *value)) {
            *value = spans[i].value;
            found = 1;
        }
    }
    if (!found) return 0;
    for (size_t i = 0; i < count; ++i) {
        icosa_span *s = &spans[i];
        if (s->active && s->value == *value) {
            s->active = !__builtin_add_overflow(*value, s->step, &s->value)
                     && s->value <= s->end;
        }
    }
    return 1;
}
",
    ),
    (
        "icosa_holds",
        "static inline int icosa_holds(const icosa_span *spans, size_t count, int64_t value) {
    for (size_t i = 0; i < count; ++i) {
        const icosa_span *s = &spans[i];
        if (s->active && s->value <= value && value <= s->end
            && (value - s->value) % s->step == 0) return 1;
    }
    return 0;
}
",
    ),
    (
        "icosa_hull",
        "static inline icosa_span icosa_hull(const icosa_span *spans, size_t count) {
    icosa_span hull = {0, -1, 1, 0};
    for (size_t i = 0; i < count; ++i) {
        const icosa_span *s = &spans[i];
        if (!s->active) continue;
        if (!hull.active || s->value < hull.value) hull.value = s->value;
        if (!hull.active || s->end > hull.end) hull.end = s->end;
        hull.active = 1;
    }
    return hull;
}
",
    ),
];

pub(crate) fn is_helper(name: &str) -> bool {
    HELPERS.iter().any(|(helper, _)| *helper == name)
}

/// The definitions that `code` needs, in order.
pub(crate) fn used(code: &str) -> String {
    let mut used: Vec<&str> = Vec::new();
    for (name, text) in HELPERS.iter().rev() {
        if code.contains(name) || used.iter().any(|later| later.contains(name)) {
            used.push(text);
        }
    }
    used.reverse();
    used.join("\n")
}
