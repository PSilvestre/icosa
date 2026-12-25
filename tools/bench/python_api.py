"""Compare scalar calls with the same queries in batches on the installed wheel."""
from statistics import median
from time import thread_time
from timeit import timeit

from icosa import Relation, Set


def measure(label, function, batch, inputs):
    def scalar():
        return [function(item) for item in inputs]

    def bulk():
        return batch(inputs)

    assert scalar() == bulk()
    number = max(5, 2048 // len(inputs))
    scalar_times, batch_times = [], []
    for i in range(7):
        order = [(scalar, scalar_times), (bulk, batch_times)]
        for call, samples in (order if i % 2 else reversed(order)):
            samples.append(timeit(call, timer=thread_time, number=number))
    a, b = [median(times) * 1e6 / (number * len(inputs)) for times in (scalar_times, batch_times)]
    print(f"{label:<12} {len(inputs):>4} inputs   {a:6.3f} → {b:6.3f} µs CPU/query   {a/b:.2f}×")


if __name__ == "__main__":
    domain = Set("[N] -> { A[i] : 0<=i<N }")
    reads = Relation("{ A[i] -> B[i+1] }")
    count = domain.cardinality()
    for size in (1, 64, 1024):
        bindings = [{"N": i + 1} for i in range(size)]
        sources = [domain.bind(row) for row in bindings]
        measure("count", domain.count, domain.count_many, bindings)
        measure("polynomial", count, count.evaluate_many, bindings)
        measure("image", reads.image, reads.image_many, sources)
