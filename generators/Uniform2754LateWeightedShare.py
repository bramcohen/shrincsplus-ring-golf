"""Emit one kernel certificate per group of loads at fixed date and width."""
import argparse
from fractions import Fraction
from math import ceil, comb
from pathlib import Path

NS = "Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted"

# For each date, the three lists give inclusive upper endpoints for k = 0,1,2.
ENDS = {
    32: ((17, 19, 21, 22, 23, 24, 26, 28), (19, 22, 24, 26, 28), (28,)),
    33: ((18, 20, 22, 24, 26, 28), (21, 25, 28), (28,)),
    34: ((20, 24, 28), (23, 28), (28,)),
    35: ((19, 22, 25, 28), (20, 24, 28), (28,)),
    **{j: ((28,), (28,), (28,)) for j in range(36, 40)},
}


def groups():
    for j, columns in ENDS.items():
        for k, ends in enumerate(columns):
            low = 10 if j < 35 else 9 if j == 35 else 11
            for high in ends:
                yield j, k, low, high
                low = high + 1


def read_plans(path):
    plans = {}
    for line in path.read_text().splitlines():
        j, k, n, u, h, z, _, _, *fields = line.split()
        key = tuple(map(int, (j, k, n)))
        if key in plans or len(fields) != key[0] + 1:
            raise ValueError(f"Duplicate plan or wrong date count for {key}")
        steps = []
        for field in fields:
            e, ratio, packed = field.split(",")
            steps.append((int(e), int(ratio), int(packed, 16)))
        plans[key] = (int(u), int(h), int(z), steps)
    return plans


def ceiling(width, n, first):
    _, ratio, bits = first

    def value(i):
        # Even fields are the entries for pending = false at depth zero.
        field = bits >> (136 * min(i, 5))
        cell = Fraction((field % 2**53) << ((field >> 53) % 256), 2**160)
        return cell * Fraction(ratio, 65536) ** max(0, i - 5)

    root = sum(comb(n, i) * (width - 1)**(n - i) * value(i) for i in range(n + 1))
    return ceil(root * 2**256 / width**n)


def emit(output, group, plan):
    j, k, low, high = group
    u, h, z, steps = plan
    width = 16 << k
    name = f"ShareR{j}K{k}N{high}"
    lines = [f"""import Uniform2754LateWeightedShare

namespace {NS}
namespace Fast.{name}

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨{width},{high},{j}⟩
def factors := Factors.ofNum {u} {h} {z}
"""]
    table, previous, proof = "Table.last", "(F.ofN 1)", "(Suffix.last factors row)"
    for t in reversed(range(j + 1)):
        e, ratio, packed = steps[t]
        lines.append(f"""
private def p{t} : Recipe := ⟨{e},{ratio},0x{packed:x}⟩
private def g{t} := p{t}.grid factors row {t} {table}
private def v{t} := p{t}.nextRatio factors row {t}
private theorem ck{t} : p{t}.check factors row {t} {table} {previous} = true := by decide +kernel
private theorem h{t} : Suffix factors row {t} g{t} v{t} :=
  Suffix.extend p{t} (by decide) {proof} ck{t}
""")
        table, previous, proof = f"g{t}", f"v{t}", f"h{t}"
    for n in range(low, high + 1):
        lines.append(f"""
def ceiling{n} : ℕ := {ceiling(width, n, steps[0])}
theorem bound{n} : Shared factors (atLoad row {n}) ceiling{n} :=
  h0.shared (n := {n}) (by decide) ceiling{n} (by decide +kernel)
""")
    lines.append(f"""
#print axioms bound{low}
end Fast.{name}
end {NS}
""")
    (output / f"Uniform2754LateWeighted{name}.lean").write_text("".join(lines))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plans", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--pilot", action="store_true")
    args = parser.parse_args()
    plans = read_plans(args.plans)
    args.output.mkdir(parents=True, exist_ok=True)
    for group in groups():
        j, k, _, high = group
        if not args.pilot or (j, k) == (32, 2):
            emit(args.output, group, plans[j, k, high])


if __name__ == "__main__":
    main()
