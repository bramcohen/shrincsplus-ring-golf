"""Price piecewise-constant gap envelopes on the tuned 200 endpoints."""
import sys
import subprocess
import re
from collections import defaultdict, Counter
from functools import cache
from pathlib import Path
from fractions import Fraction
from decimal import Decimal, localcontext

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import BandSieve2752 as band
from Uniform2752InteriorGrid import S, endpoints, table

# Reuse the band comparison with a finer upward rounding of lambda.
UNIT = 10**9
RAW = S.bins


@cache
def grouped(start, width, i):
    if i < start:
        return RAW(i)
    result = {}
    for key, rows in RAW(i).items():
        box = defaultdict(Counter)
        for low, coeff in rows:
            slot = low // width * width
            for col, n in coeff:
                box[slot][col] += n
        result[key] = sorted(((low, tuple(row.items())) for low, row in box.items()), reverse=True)
    return result


def ticks(q):
    path = ROOT / f"src/Uniform2752InteriorBandTicks_q{q}.lean"
    for k, block in enumerate(path.read_text().split("@[irreducible] def bands_")[1:]):
        u = 16 << k
        first = next(s for s, x in enumerate(band.P.basic(u, q)) if x)
        for line in block.splitlines():
            if line.startswith(("  (true,", "  (false,")):
                e, j, _, n = [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", line)]
                if line.startswith("  (true,"):
                    yield n, None
                else:
                    yield n, (band.front_bound(u, q, j, e), min(2, max(0, first-j-1)))


def measure(start, width, refs, schedule):
    assert start >= 1 and width >= 1
    S.bins = lambda i: grouped(start, width, i)
    extra = 0
    worst = UNIT
    try:
        for q in refs:
            ratios, scale = [], [UNIT] * 3
            for end in endpoints(q, False):
                new = S.sieve.__wrapped__(q, end)
                for r in range(len(ratios), end+1):
                    for f in range(3):
                        for x, y in zip(new[f], refs[q][r][f], strict=True):
                            if x > y:
                                assert y > 0, (q, r, f, x)
                                scale[f] = max(scale[f], (x*UNIT+y-1)//y)
                    ratios.append(tuple(scale))
            for n, coord in schedule[q]:
                if coord is not None:
                    r, f = coord
                    k = ratios[r][f]
                    worst = max(worst, k)
                    extra += (k-UNIT)*n
    finally:
        S.bins = RAW
    rows = sum(len(v) for i in range(29) for v in grouped(start,width,i).values())
    total = Fraction((2526828315+3752528)*UNIT+extra, UNIT*2**20)
    def render(x):
        with localcontext() as ctx:
            ctx.prec = 36
            return format(Decimal(x.numerator)/Decimal(x.denominator), ".12f")

    print(start, width, rows, worst, extra, render(total),
          render(total-Fraction(241335,100)), render(total-Fraction(25033,10)), flush=True)


def source_bytes():
    for rev in ["a466b0d9b90d1145c0b0153420559362e3935010",
                "91a2f80a113a42b3df18627e6b68f39251a905f1"]:
        tree = subprocess.check_output(
            ["git", "ls-tree", "-rl", rev, "src/"], cwd=ROOT, text=True)
        sizes = Counter()
        files = 0
        for line in tree.splitlines():
            m = re.search(r"src/Uniform2752InteriorBandSieveBinsData(\d+).*\.lean$", line)
            if m:
                sizes[int(m[1])] += int(line.split()[3])
                files += 1
        assert set(sizes) == set(range(34))
        print(rev[:9], files, sum(sizes.values()), sum(sizes[i] for i in range(1,29)),
              flush=True)


def main():
    source_bytes()
    schedule = {q:list(ticks(q)) for q in range(4,29)}
    assert sum(map(len,schedule.values())) == 9704
    assert sum(n for rows in schedule.values() for n,_ in rows) == 2526828315
    refs = {q:table(q, False, False) for q in schedule}
    print("start width rows max_lambda_ppb extra_nanoticks total_microG delta_2413.35 delta_2503.3", flush=True)
    for item in sys.argv[1:] or ["1,1", "1,129", "1,2", "2,129", "4,129", "7,129", "12,129"]:
        start, width = map(int, item.split(","))
        measure(start, width, refs, schedule)


if __name__ == "__main__":
    main()
