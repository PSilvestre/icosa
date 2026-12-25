// The system ISL as a benchmark worker.
#include "worker.h"
#include <isl/cpp.h>
#include <isl/options.h>
#include <isl/union_map.h>
#include <isl/version.h>
#include <sstream>

bool schedule(isl::ctx ctx, Timing timing, const string &domain,
              const string &chain, const string &near) {
  if (isl_options_set_schedule_algorithm(ctx.get(),
                                         ISL_SCHEDULE_ALGORITHM_ISL) < 0)
    return false;
  auto d = isl::union_set(ctx, domain);
  auto valid =
      isl::union_map(ctx, chain).intersect_domain(d).intersect_range(d);
  auto locality =
      isl::union_map(ctx, near).intersect_domain(d).intersect_range(d);
  auto constraints =
      isl::schedule_constraints::on_domain(d).set_validity(valid).set_proximity(
          locality);
  auto result = measure(timing, [&] { return constraints.compute_schedule(); });
  auto map = result.map().intersect_domain(d);
  auto bad = isl::manage(isl_union_map_lex_ge_at_multi_union_pw_aff(
      valid.copy(), isl_multi_union_pw_aff_from_union_map(map.copy())));
  return map.domain().is_equal(d) && bad.is_empty();
}

bool islOp(isl::ctx ctx, const string &op, Timing timing, const string &left,
           const string &right, const string &expected) {
  if (op == "schedule")
    return schedule(ctx, timing, left, right, expected);
  auto a = isl::set(ctx, left), b = isl::set(ctx, right);
  if (op == "lexmin") {
    auto result = measure(timing, [&] { return a.lexmin(); });
    if (expected == "empty")
      return result.is_empty();
    auto point = result.sample_point();
    std::istringstream values(expected);
    int64_t x;
    for (int i = 0; i < isl_set_dim(a.get(), isl_dim_set); ++i) {
      auto value = isl::manage(isl_point_get_coordinate_val(point.get(), isl_dim_set, i));
      if (!(values >> x) || value.get_num_si() != x)
        return false;
    }
    return result.is_singleton();
  }
  // A set keeps its first answer to these two queries.
  auto fresh = [&] { return isl::set(ctx, left); };
  if (op == "empty")
    return measure(timing, fresh, [](const isl::set &s) {
             return s.is_empty();
           }) == (expected == "true");
  if (op == "equal")
    return measure(timing, [&] { return a.is_equal(b); }) ==
           (expected == "true");
  if (op == "sample" || op == "offsets")
    return (isl_point_is_void(measure(timing, fresh, [](const isl::set &s) {
                                return s.sample_point();
                              }).get()) == isl_bool_false) ==
           (expected == "true");
  auto result = measure(timing, [&] {
    if (op == "intersection")
      return a.intersect(b);
    if (op == "union")
      return a.unite(b);
    if (op == "difference")
      return a.subtract(b);
    if (op == "project")
      return isl::manage(isl_set_project_out(a.copy(), isl_dim_set, 0, 1));
    std::abort();
  });
  return result.is_equal(isl::set(ctx, expected));
}

int main(int argc, char **argv) {
  if (argc == 2 && string(argv[1]) == "--version") {
    std::cout << isl_version();
    return 0;
  }
  auto *ctx = isl_ctx_alloc();
  int status = worker(argc, argv,
                      [&](const string &op, Timing timing, const string &a,
                          const string &b, const string &c) {
                        return islOp(ctx, op, timing, a, b, c);
                      });
  isl_ctx_free(ctx);
  return status;
}
