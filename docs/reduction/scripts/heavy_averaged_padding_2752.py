"""Price the seven-load Heavy padding schedule and the remaining Sweep checks."""

from fractions import Fraction
from itertools import product
from math import ceil
from pathlib import Path
import re


SOURCE = Path(__file__).resolve().parents[3] / "src"
OMITTED = (33, 35, 37, 39, 41, 43, 44)
SPILL = 21_242
WIDTHS = (16, 32, 64)
FIRST_SWEEP = 46
ORIGINAL_DEEP_TICKS = 520_025_277


def rows_between(module, start, stop):
    source = (SOURCE / f"{module}.lean").read_text()
    rows = source.split(start, 1)[1].split(stop, 1)[0]
    return [tuple(map(int, re.findall(r"\d+", row)))
            for row in re.findall(r"\[([\d,\s]+)\]", rows)]


def padding_extra(pooled, first, middle, averaged, shared_spill):
    """Round each reused row and return the increase over the original prices."""
    ticks = 0
    copied_spill = {}
    for load in OMITTED:
        endpoint = next(r for r in range(load + 1, 46) if r not in OMITTED)
        for width_index, width in enumerate(WIDTHS):
            failure = (Fraction(3, 2 * width), Fraction(3, 2048)) if averaged else (
                Fraction(4, width), Fraction(4, width))
            pool = Fraction(pooled[width_index][load], pooled[width_index][endpoint])
            early = pool / (1 - failure[0]) ** (endpoint - load)
            late = pool / (1 - failure[1]) ** (endpoint - load)
            ticks += ceil(early * first[width_index][endpoint - 29]) - first[width_index][load - 29]
            charge = middle[width_index][endpoint - 29]
            ticks += ceil(late * (charge if shared_spill else charge + SPILL))
            ticks -= middle[width_index][load - 29]
            key = (width_index, endpoint)
            copied_spill[key] = copied_spill.get(key, 0) + late
    if shared_spill:
        ticks += ceil(SPILL * max(copied_spill.values()))
    return ticks


def sweep_schedules(pooled, sweep, widths, required):
    """Minimum rounded premium for each number of retained load endpoints."""
    final = max(required)
    best = {FIRST_SWEEP - 1: {0: (0, ())}}
    for right in range(FIRST_SWEEP, final + 1):
        best[right] = {}
        for left in range(FIRST_SWEEP - 1, right):
            if any(left < fixed < right for fixed in required):
                continue
            extra = 0
            for k in widths:
                if right >= FIRST_SWEEP + len(sweep[k]):
                    continue
                price = sweep[k][right - FIRST_SWEEP]
                for load in range(left + 1, right):
                    factor = Fraction(pooled[k][load], pooled[k][right])
                    extra += ceil(factor * price) - sweep[k][load - FIRST_SWEEP]
            for count, (cost, schedule) in best[left].items():
                candidate = (cost + extra, (*schedule, right))
                current = best[right].get(count + 1)
                if current is None or candidate < current:
                    best[right][count + 1] = candidate
    return best[final]


def main():
    pooled = rows_between("Alias29Pooled", "def bank", "def pooled")[:3]
    first = rows_between("Uniform2752LargeOriginalCaps", "def firstOriginal", "def middleOriginal")
    middle = rows_between("Uniform2752LargeOriginalCaps", "def middleOriginal", "private theorem")
    sweep = rows_between("Uniform2752LargePortTotals", "def sweepTicks", "if q < 46")
    assert [len(row) for row in first + middle] == [17] * 6
    assert [sum(row) for row in sweep] == [1_199_707, 4_037_459, 47_150]
    for k, row in enumerate(sweep):
        rerated = [Fraction(value, pooled[k][load])
                   for load, value in enumerate(row, FIRST_SWEEP)]
        assert rerated == sorted(rerated)

    cap = (Fraction(71_358, 100) - Fraction(109 * 4002, 4379)) * 2**20
    spare = int(cap) - ORIGINAL_DEEP_TICKS
    original = padding_extra(pooled, first, middle, averaged=False, shared_spill=False)
    averaged = padding_extra(pooled, first, middle, averaged=True, shared_spill=False)
    shared = padding_extra(pooled, first, middle, averaged=True, shared_spill=True)
    print(f"Heavy headroom {spare}")
    print(f"Padding premiums {original} {averaged} {shared}")

    endpoints = [FIRST_SWEEP + len(row) - 1 for row in sweep]
    common = sweep_schedules(pooled, sweep, range(3), {*endpoints, FIRST_SWEEP})
    cost, kept = next(result for _, result in sorted(common.items()) if result[0] <= spare - averaged)
    checks = sum(sum(q <= endpoint for q in kept) for endpoint in endpoints)
    print(f"Common Sweep {checks} checks {cost} ticks at {kept}")

    separate = [sweep_schedules(pooled, sweep, (k,), {endpoint})
                for k, endpoint in enumerate(endpoints)]
    cheapest = {}
    for counts in product(*(options.keys() for options in separate)):
        cost = sum(separate[k][count][0] for k, count in enumerate(counts))
        choices = tuple(separate[k][count][1] for k, count in enumerate(counts))
        count = sum(counts)
        candidate = (cost, choices)
        if count not in cheapest or candidate < cheapest[count]:
            cheapest[count] = candidate
    for remaining in (spare - averaged, spare - shared):
        count = min(count for count, (cost, _) in cheapest.items() if cost <= remaining)
        cost, choices = cheapest[count]
        print(f"Separate Sweep {count} checks {cost} ticks at {choices}")


if __name__ == "__main__":
    main()
