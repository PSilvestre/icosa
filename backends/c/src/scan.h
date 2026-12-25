typedef struct {
    int64_t value, end, step;
    int active;
} icosa_span;

static inline int64_t icosa_mod(int64_t x, int64_t d) {
    int64_t r = x % d;
    return r < 0 ? r + d : r;
}

static inline int64_t icosa_bound(int64_t x, int64_t d, int lower) {
    return x / d + (lower ? (x % d > 0) : -(x % d < 0));
}

static inline icosa_span icosa_start(int64_t lo, int64_t hi, int64_t r, int64_t d) {
    icosa_span span = {0, hi, d, 0};
    int64_t delta = icosa_mod(r, d) - icosa_mod(lo, d);
    if (delta < 0) delta += d;
    if (!__builtin_add_overflow(lo, delta, &span.value)) span.active = span.value <= hi;
    return span;
}

static inline int icosa_next(icosa_span *spans, size_t count, int64_t *value) {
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
