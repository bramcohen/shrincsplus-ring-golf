"""Search fixed exit bands for the interior bound and replay the chosen plan."""

import argparse
from collections import Counter
from hashlib import sha256
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeInteriorFold as F

MENU = ((), (4,), (2, 6), (1, 3, 7), (1, 2, 4, 8), (1, 2, 3, 6, 12))
TICKS = 1 << 20
STOP = 16000
LOADS = (22, 18, 26, 14, 10, 6, 28, 24, 20, 16, 12, 8, 4, 27, 23,
         19, 15, 11, 7, 25, 21, 17, 13, 9, 5)


def groups():
    for q in LOADS:
        for u in (16, 32, 64):
            first = next(s for s, x in enumerate(F.X.basic(u, q)) if x)
            for triple in (0, 1):
                for j in range(max(1, first - 2) if triple else 1, 28):
                    yield u, q, j, triple


def caps(q, index):
    return tuple(e for e in MENU[index] if e < q) + (q,)


def evaluate(key, indices):
    u, q, j, branch = key
    triple = bool(branch)
    weight = F.J.weights()[u, q] / (u**q * F.W.ROUND)
    prices = {}
    ticks = {}
    for index in indices:
        total = previous = 0
        for e in caps(q, index):
            if e not in prices:
                prices[e] = F.P.rates(u, q, e, j, triple, cover_price=F.price)
            if (previous, e) not in ticks:
                x = F.value(u, q, j, triple, e, previous, prices[e])
                ticks[previous, e] = ceil(weight * x)
            total += ticks[previous, e]
            previous = e
        yield total
        if total <= STOP:
            return


def choose(options, budget):
    """Minimize band count, then ticks. Prune by a separable lower bound."""
    def best(p):
        return [min((x + p * n, x, n) for n, x, _ in row) for row in options]

    # Find the last integer penalty whose independent minimizers still fit.
    low, high = 0, budget + 1
    if sum(x for _, x, _ in best(0)) > budget:
        raise ValueError("No tested plan fits")
    while high - low > 1:
        mid = (high + low) // 2
        if sum(x for _, x, _ in best(mid)) <= budget:
            low = mid
        else:
            high = mid
    base = best(low)
    limit = sum(n for _, _, n in base)
    slack = budget + low * limit - sum(score for score, _, _ in base)
    # A plan using <= limit bands and <= budget ticks has total excess
    # at most slack. Keep the cheapest partial plan at each band count.
    dp = {0: (0, b"")}
    for row, (score, _, _) in zip(options, base, strict=True):
        nxt = {}
        for n, x, index in row:
            delta = x + low * n - score
            if delta > slack:
                continue
            suffix = bytes([index])
            for count, (used, plan) in dp.items():
                cost = used + delta
                if cost <= slack and (count + n not in nxt or cost < nxt[count + n][0]):
                    nxt[count + n] = cost, plan + suffix
        dp = nxt
    floor = sum(score for score, _, _ in base)
    return min((n, floor + excess - low * n, plan)
               for n, (excess, plan) in dp.items()
               if floor + excess - low * n <= budget)


def combine(files, budget, replay):
    keys = list(groups())
    rows = {}
    for path in files:
        for line in path.read_text().splitlines():
            u, q, j, branch, *values = map(int, line.split())
            key = u, q, j, branch
            assert key not in rows and values and min(values) >= 0
            assert len(values) <= len(MENU)
            if replay:
                assert len(values) == 1
            else:
                assert len(values) == len(MENU) or values[-1] <= STOP
                assert all(x > STOP for x in values[:-1])
            rows[key] = values
    assert set(keys) == set(rows) and len(keys) == 3825
    spill = sum(ceil(w * F.W.spill(u, q)) for (u, q), w in F.J.weights().items())
    if replay:
        plan = load_plan(replay)
        amount = sum(row[0] for row in rows.values())
    else:
        options = [[(len(caps(key[1], i)), x, i) for i, x in enumerate(rows[key])]
                   for key in keys]
        n, amount, plan = choose(options, budget - spill)
        assert amount == sum(rows[key][i] for key, i in zip(keys, plan, strict=True))
    text = "".join(map(str, plan))
    counts = Counter(len(caps(key[1], i)) for key, i in zip(keys, plan, strict=True))
    bands = sum(k * v for k, v in counts.items())
    if not replay:
        assert n == bands
    print("Plan", text)
    print("SHA256", sha256(text.encode()).hexdigest())
    print("Groups by bands", sorted(counts.items()), "total bands", bands)
    print("Spill", spill, "nonspill", amount, "ticks", amount + spill,
          "µG", (amount + spill) / TICKS)
    assert amount + spill <= budget


def load_plan(path):
    line, = (s for s in path.read_text().splitlines() if s.startswith("Plan "))
    digits = line.split()[1]
    assert len(digits) == 3825 and set(digits) <= set("012345")
    return bytes(map(int, digits))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--shard", type=int, choices=range(4))
    parser.add_argument("--combine", type=Path, nargs="+")
    parser.add_argument("--plan", type=Path)
    parser.add_argument("--budget", type=int, default=5007 * TICKS // 2, help="whole ticks")
    args = parser.parse_args()
    if args.combine:
        assert args.shard is None
        return combine(args.combine, args.budget, args.plan)
    plan = load_plan(args.plan) if args.plan else None
    for i, key in enumerate(groups()):
        u, q, _, _ = key
        if args.shard is not None and (3 * LOADS.index(q) + (16, 32, 64).index(u)) % 4 != args.shard:
            continue
        indices = [plan[i]] if plan else range(len(MENU))
        print(*key, *evaluate(key, indices), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
