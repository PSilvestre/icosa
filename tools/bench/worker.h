// Time one operation on prepared inputs and return the result of the warmup call.
#pragma once
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#ifdef ALLOCATION_METRICS
#include <atomic>
#include <gperftools/malloc_hook_c.h>

static std::atomic<size_t> calls, bytes;
static void countAllocation(const void *, size_t size) {
  ++calls;
  bytes += size;
}
#endif

using std::string;

struct Timing {
  int runs, batch;
};

// Every call gets an input of its own from `make`, which is not timed.
template <class Make, class F> auto measure(Timing timing, Make make, F op) {
  using Timer = std::chrono::steady_clock;
  auto first = make();
#ifdef ALLOCATION_METRICS
  if (!MallocHook_AddNewHook(countAllocation))
    std::abort();
#endif
  auto warm = op(first);
#ifdef ALLOCATION_METRICS
  if (!MallocHook_RemoveNewHook(countAllocation))
    std::abort();
  std::cerr << "allocations=" << calls << " bytes_allocated=" << bytes << '\n';
#endif
  for (int i = 0; i < timing.runs; ++i) {
    std::vector<decltype(first)> inputs;
    for (int j = 0; j < timing.batch; ++j)
      inputs.push_back(make());
    auto start = Timer::now();
    for (const auto &input : inputs) {
      auto result = op(input);
      asm volatile("" : : "g"(&result) : "memory");
    }
    auto ns = std::chrono::duration_cast<std::chrono::nanoseconds>(
        Timer::now() - start);
    std::cout << ns.count() << '\n';
  }
  return warm;
}

template <class F> auto measure(Timing timing, F op) {
  return measure(timing, [] { return 0; }, [&](int) { return op(); });
}

// Pass the operation and the first three input lines to `run`.
template <class F> int worker(int argc, char **argv, F run) {
  string a, b, c;
  if (argc != 4 || !std::getline(std::cin, a) || !std::getline(std::cin, b) ||
      !std::getline(std::cin, c))
    return 2;
  std::atexit([] {
    std::ifstream status("/proc/self/status");
    string line;
    while (std::getline(status, line))
      if (line.compare(0, 6, "VmHWM:") == 0)
        std::cerr << "peak_kib=" << std::stoll(line.substr(6)) << "\n";
  });
  Timing timing{std::stoi(argv[2]), std::stoi(argv[3])};
  return run(argv[1], timing, a, b, c) ? 0 : 1;
}
