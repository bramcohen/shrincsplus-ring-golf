"""Test rerating the maximum-load binomial sum at smaller loads."""
import ast
from fractions import Fraction as Q
from math import ceil
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).parent))
from size_balance_blocks_2752 import MICRO, TICKS, partitions, read
from size_late_exact_2752 import literals, replay


def endpoint_costs(k, ticks, numerators, weights):
    u = 16 << k

    def price(n, m):
        unit = u**n * 4096**n * 4 * replay.R.T.WORD**(n+1) * 2**72 * 2048**n
        denominator = unit * (2**38 * (u-1))**(m-n)
        return ceil(weights[u, n] * numerators[m-7] / denominator)

    assert [price(n, n) for n in range(7, 29)] == ticks
    best = [{0: (0, ())}]
    for m in range(7, 29):
        options = {}
        for n in range(7, m+1):
            extra = sum(price(q, m) - ticks[q-7] for q in range(n, m+1))
            for b, (cost, ends) in best[n-7].items():
                candidate = cost+extra, ends+(m,)
                options[b+1] = min(options.get(b+1, candidate), candidate)
        best.append(options)
    return best[-1]


def main():
    low = ast.literal_eval(read("Uniform2752RetainAssembly").split(
        "def pairTicks : List ℕ :=")[1].split("def pairCap")[0].strip())[2:]
    table, fees = read("LateDirectSixFees").split("def ticks")
    rows = r"\| [012] => \[([^\]]+)\]"
    ticks = [list(map(int, row.split(",")))[6:] for row in re.findall(rows, fees)]
    nums = [literals(row) for row in re.findall(rows, table)]
    weights = replay.E.weights(tuple((k, n) for k in range(3) for n in range(7, 29)))
    front = {0: (0, ())}
    for k in range(3):
        best = {}
        for b, (value, ends) in endpoint_costs(k, ticks[k], nums[k], weights).items():
            for j, (cost, prior) in front.items():
                candidate = value+cost, prior+(ends,)
                best[b+j] = min(best.get(b+j, candidate), candidate)
        front = best
    print("late room", 1326*TICKS - 1197539527)
    print("late 24", front[24][0], "late 25", front[25])
    room = 2576 - Q(1016573717+117578906, MICRO) - Q(1197539527, TICKS)
    prices = sorted((i+j, Q(x, MICRO)+Q(y, TICKS), i, j)
                    for i, (x, _) in partitions(low, 3).items()
                    for j, (y, _) in front.items())
    count, cost, i, j = next(row for row in prices if row[1] <= room)
    print("best", count, i, j, cost, "previous", min(v for b, v, _, _ in prices if b == count-1))
    cap = max(ticks[2])
    n, m, u = 11, 28, 64
    den = u**n * 4096**n * 4 * replay.R.T.WORD**(n+1) * 2**72 * 2048**n
    ratio = cap * den * (2**38*(u-1))**(m-n) / (weights[u, n] * nums[2][-1])
    print("scale threshold ppb", int(ratio*10**9))


if __name__ == "__main__":
    main()
