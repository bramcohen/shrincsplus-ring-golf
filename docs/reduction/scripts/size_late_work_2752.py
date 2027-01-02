"""Screen recomputation schedules against a grouped multiplication upper bound."""
from collections import Counter
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).parent))
from size_late_tags_2752 import count


def main():
    slots = Counter()
    jumps = Counter()
    pools = 0
    peaks = []
    for n in range(7, 29):
        before = sum(jumps[i, i+1] for i in range(10))
        profiles = [Counter() for _ in range(10)]
        profiles[0] = Counter({(k, 0): 3 for k in range(n+1)})
        pages = []
        count(n, pages, profiles)
        assert pages[0] % 3 == 0
        pages[0] //= 3
        peaks.extend((pages[i]+pages[i+1], n, i+1) for i in range(9))
        pools += 6*max(n-10, 0)+18*(n+1)

        @cache
        def work(k, x, levels):
            if not levels:
                return 0
            return 4*sum(1+work(s, j-s, levels-1)
                         for j in range(k, min(10, n-x)+1) for s in range(j+1))

        for b in range(10):
            rows = profiles[b]
            slots[b] += sum(rows.values())
            for stop in range(b+1, 11):
                if b:
                    jumps[b, stop] += sum(num*work(k, x, stop-b) for (k, x), num in rows.items())
                else:
                    jumps[b, stop] += 12*sum(1+(work(s, k-s, stop-1) if s <= 10 else 0)
                                             for k in range(n+1) for s in range(k+1))
        if n == 28:
            print("28", sum(jumps[i, i+1] for i in range(10))-before)
    print("slots", [slots[b] for b in range(10)], pools)
    peak = max(peaks)[0]
    print("live", peak, [(n, b) for value, n, b in peaks if value == peak],
          "two bytes", 2*peak, "32 bytes", 32*peak)
    offers = []
    for mask in range(512):
        kept = tuple(i for i in range(1, 10) if mask & (1 << (i-1)))
        sequence = (0,)+kept+(10,)
        amount = sum(jumps[a, b] for a,b in zip(sequence, sequence[1:]))
        total = pools + sum(slots[i] for i in kept)
        size = 5*((total*15+31)//32)
        offers.append((amount, size, kept))
    for bound in (800000, 1100000, 1400000, 1700000, 2000000, 4000000):
        print(bound, min(x for x in offers if x[1] <= bound))
    for keep in ((2, 5, 8), (2, 4, 6, 8), (2, 6)):
        print(next(x for x in offers if x[2] == keep))


if __name__ == "__main__":
    main()
