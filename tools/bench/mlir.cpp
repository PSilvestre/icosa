// MLIR's Presburger library as a benchmark worker.
#include "worker.h"
#include <mlir/Analysis/Presburger/PresburgerRelation.h>
#include <sstream>

using namespace mlir::presburger;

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
  if (op == "empty")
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

int main(int argc, char **argv) {
  return worker(argc, argv,
                [](const string &op, Timing timing, const string &,
                   const string &, const string &expected) {
                  return mlirOp(op, timing, expected);
                });
}
