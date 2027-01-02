"""Compare constant and affine envelopes for the normalized FinalP targets."""

from fractions import Fraction
from pathlib import Path
import re


SOURCE = Path(__file__).resolve().parents[3] / "src"
CHOSEN_LOADS = (range(9, 28), range(12, 26))


def table_inputs():
    source = (SOURCE / "Uniform2752ColumnsTargets.lean").read_text()
    targets = {
        (int(k), int(i) + 1): tuple(Fraction(value) for value in triple.split(", "))
        for k, i, triple in re.findall(
            r"\| (\d+), (\d+) => \((\d+/\d+, \d+/\d+, \d+/\d+)\)", source)
    }
    source = (SOURCE / "Alias29CostLiteral.lean").read_text()
    literals = {
        (int(k), int(i) + 1): (int(mean), int(fee))
        for k, i, mean, fee in re.findall(r"\| (\d+),(\d+) => \((\d+),(\d+)\)", source)
    }
    source = (SOURCE / "Alias29Pooled.lean").read_text()
    bank = source.split("def bank", 1)[1].split("def pooled", 1)[0]
    pooled = [tuple(map(int, re.findall(r"\d+", row)))
              for row in re.findall(r"\[([\d,\s]+)\]", bank)][:3]
    assert set(targets) == {(k, q) for k, loads in enumerate(CHOSEN_LOADS) for q in loads}
    assert (len(literals), len(pooled)) == (84, 3)
    return targets, literals, pooled


def column_data():
    targets, literals, pooled = table_inputs()
    # Short2755.acc, Z, Z1, npos and Windows.Zm. The tier slots are from
    # Alias29Distinct. Load.scale and Load.commonPrice supply the other factors.
    base = 39 * 135 * 255**3
    acc = Fraction(2**81 * base * 255**12 * (2**62 // 255**6) * 4002, 2**256)
    z1 = 5 * 960 + 6 * (992 - 960)
    z3 = 5 * 312 + 6 * (412 - 312)
    zm = 2**18 * z1 * z3 - (36 * 614407 + 512 * 36 * 82 + 512 * z1 * 6 * 2)
    npos = (2**18 * 960 * 312, 2**18 * (960 * 100 + 32 * 312), 2**18 * 32 * 100)
    data = {}
    for k in range(3):
        cap = acc * 2**127 * Fraction((745, 820, 828)[k], 29 * zm)
        for q in range(1, 29):
            weight = Fraction(5713, 4002) * npos[k] * Fraction(pooled[k][q], 2**200) * cap
            if (k, q) in targets:
                mean, half_lane, fee = targets[k, q]
                diagonal = 4 * half_lane / 7
            else:
                mean_nat, fee_nat = literals[k, q]
                scale = 2**192 * (16 * 2**k)**q
                mean, fee = Fraction(mean_nat, scale), Fraction(fee_nat, scale)
                diagonal = min(mean / 2, fee)
            data[k, q] = (weight, mean, fee, diagonal)
    return data


def excess(rows, column, affine):
    ratios = [row[column] / row[2] for row in rows]
    if len(ratios) == 1:
        return Fraction(0)
    slope = (ratios[-1] - ratios[0]) / (len(ratios) - 1) if affine else Fraction(0)
    intercept = max(value - slope * i for i, value in enumerate(ratios))
    return sum(weight * fee * (intercept + slope * i - ratios[i])
               for i, (weight, _, fee, _) in enumerate(rows))


def partitions(rows, loads, affine):
    """Minimize diagonal excess, then mean excess, for each number of intervals."""
    best = [{0: (Fraction(0), Fraction(0), ())}]
    for end in range(1, len(rows) + 1):
        candidates = {}
        for start in range(end):
            block = rows[start:end]
            diagonal = excess(block, 3, affine)
            mean = excess(block, 1, affine)
            for count, (d, m, ends) in best[start].items():
                candidate = (d + diagonal, m + mean, (*ends, loads[end - 1]))
                current = candidates.get(count + 1)
                if current is None or candidate < current:
                    candidates[count + 1] = candidate
        best.append(candidates)
    return best[-1]


def main():
    from math import ceil, floor

    data = column_data()
    limits = (Fraction(29625, 10**6), Fraction(9625, 10**6) - Fraction(30980811, 151000000000000),
              Fraction(704628, 10**8))
    margin = tuple(cap - sum(row[0] * row[column] for row in data.values())
                   for column, cap in enumerate(limits, 1))
    assert all(value > 0 for value in margin)
    print("Margin millionths of micro-G", *(floor(value * 10**12) for value in margin))
    for label, affine in (("constant", False), ("affine", True)):
        first, second = (partitions([data[k, q] for q in loads], loads, affine)
                         for k, loads in enumerate(CHOSEN_LOADS))
        merged = {}
        for n, (d, m, ends) in first.items():
            for n2, (d2, m2, ends2) in second.items():
                candidate = (d + d2, m + m2, ends, ends2)
                current = merged.get(n + n2)
                if current is None or candidate < current:
                    merged[n + n2] = candidate
        count = min(n for n, (d, _, _, _) in merged.items() if d <= margin[2])
        diagonal, mean, ends16, ends32 = merged[count]
        assert mean <= margin[0]
        previous = merged[count - 1][0]
        print(label, count, ends16, ends32, "extra ceiling millionths of micro-G",
              ceil(mean * 10**12), ceil(diagonal * 10**12),
              "previous diagonal floor", floor(previous * 10**12))


if __name__ == "__main__":
    main()
