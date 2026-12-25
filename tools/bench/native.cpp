// Benchmark only native operations on prepared inputs. Check the warmup result.
#include <chrono>
#include <iostream>
#include <isl/cpp.h>
#include <isl/options.h>
#include <isl/union_map.h>
#include <isl/version.h>
#include <mlir/Analysis/Presburger/PresburgerRelation.h>
#include <string>
#include <fstream>
#include <sstream>
#include <vector>
#ifdef ALLOCATION_METRICS
#include <gperftools/malloc_hook_c.h>
#include <atomic>

static std::atomic<size_t> calls, bytes;
static void countAllocation(const void *, size_t size) {
  ++calls;
  bytes += size;
}
#endif

using namespace mlir::presburger;
using std::string;
using Timer = std::chrono::steady_clock;

struct Timing {
  int runs, batch;
};
template <class F> auto measure(Timing timing, F op) {
#ifdef ALLOCATION_METRICS
  if (!MallocHook_AddNewHook(countAllocation))
    std::abort();
#endif
  auto warm = op();
#ifdef ALLOCATION_METRICS
  if (!MallocHook_RemoveNewHook(countAllocation))
    std::abort();
  std::cerr << "allocations=" << calls << " bytes_allocated=" << bytes << '\n';
#endif
  for (int i = 0; i < timing.runs; ++i) {
    auto start = Timer::now();
    for (int j = 0; j < timing.batch; ++j) {
      auto result = op();
      asm volatile("" : : "g"(&result) : "memory");
    }
    auto ns = std::chrono::duration_cast<std::chrono::nanoseconds>(
        Timer::now() - start);
    std::cout << ns.count() << '\n';
  }
  return warm;
}

PresburgerSet readSet() {
  unsigned dims, rows;
  if (!(std::cin >> dims >> rows))
    std::abort();
  IntegerPolyhedron poly(PresburgerSpace::getSetSpace(dims));
  std::vector<int64_t> row(dims + 1);
  for (unsigned i = 0; i < rows; ++i) {
    char kind;
    std::cin >> kind;
    for (auto &x : row)
      if (!(std::cin >> x))
        std::abort();
    if (kind == '=')
      poly.addEquality(row);
    else
      poly.addInequality(row);
  }
  return PresburgerSet(poly);
}

bool mlirOp(const string &op, Timing timing, const string &expected) {
  auto a = readSet(), b = readSet();
  if (op == "lexmin") {
    auto point = measure(timing, [&] { return a.getDisjunct(0).findIntegerLexMin(); });
    if (expected == "empty")
      return point.isEmpty();
    if (!point.isBounded())
      return false;
    std::istringstream values(expected);
    int64_t x;
    for (unsigned i = 0; i < point->size(); ++i)
      if (!(values >> x) || (*point)[i] != x)
        return false;
    return point->size() == a.getDisjunct(0).getNumDimVars();
  }
  if (op == "empty" || op == "infeasible")
    return measure(timing, [&] { return a.isIntegerEmpty(); }) ==
           (expected == "true");
  if (op == "equal")
    return measure(timing, [&] { return a.isEqual(b); }) ==
           (expected == "true");
  if (op == "sample" || op == "offsets")
    return measure(timing, [&] {
             llvm::SmallVector<llvm::DynamicAPInt> sample;
             return a.findIntegerSample(sample);
           }) == (expected == "true");
  auto result = measure(timing, [&] {
    if (op == "intersection")
      return a.intersect(b);
    if (op == "union")
      return a.unionSet(b);
    if (op == "difference")
      return a.subtract(b);
    std::abort();
  });
  return result.isEqual(readSet());
}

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
  if (op == "empty" || op == "infeasible")
    return measure(timing, [&] { return a.is_empty(); }) ==
           (expected == "true");
  if (op == "equal")
    return measure(timing, [&] { return a.is_equal(b); }) ==
           (expected == "true");
  if (op == "sample" || op == "offsets")
    return (isl_point_is_void(
                measure(timing, [&] { return a.sample_point(); }).get()) ==
            isl_bool_false) == (expected == "true");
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
  if (argc != 5)
    return 2;
  string a, b, c;
  if (!std::getline(std::cin, a) || !std::getline(std::cin, b) ||
      !std::getline(std::cin, c))
    return 2;
  std::atexit([] {
    std::ifstream status("/proc/self/status");
    std::string line;
    while (std::getline(status, line))
      if (line.compare(0, 6, "VmHWM:") == 0)
        std::cerr << "peak_kib=" << std::stoll(line.substr(6)) << "\n";
  });
  Timing timing{std::stoi(argv[3]), std::stoi(argv[4])};
  if (string(argv[1]) == "mlir")
    return mlirOp(argv[2], timing, c) ? 0 : 1;
  auto *ctx = isl_ctx_alloc();
  bool ok = islOp(ctx, argv[2], timing, a, b, c);
  isl_ctx_free(ctx);
  return ok ? 0 : 1;
}
