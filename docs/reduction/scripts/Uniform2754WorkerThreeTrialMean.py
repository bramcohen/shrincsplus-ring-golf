"""Item 14. Check the hybrid ordinary bounds and nine funded windows.

Without --grid the selected subtotals are hypotheses. With --grid their
arithmetic is also checked. No numerical test establishes a physical law.
"""

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
from hashlib import sha256
from math import ceil
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeTrial as trial
from Uniform2754WorkerThreeTrial import C, CUT, S, U, receipt


@dataclass(frozen=True)
class Case:
    label: str
    w16: range
    w32: range
    sel_excess: int
    sel_mean: int | None
    repair: int
    high: int
    excess: int
    mean: int
    pairs: int
    use_direct: bool = True

    def selected(self):
        return {(16, n) for n in self.w16} | {(32, n) for n in self.w32}


CASES = (
    Case("14", range(11, 25), range(0), 7673, 22924, 9712, 1090, 21190, 40210, 186),
    Case("13", range(12, 25), range(0), 7491, 21998, 9623, 982, 21310, 40330, 186),
    Case("18E", range(9, 27), range(0), 7956, None, 9712, 1150, 20812, 50259, 444),
    Case("16E", range(10, 26), range(0), 7860, None, 9623, 1090, 20855, 50170, 440),
    Case(
        "16W", range(11, 25), range(18, 20), 7904, None, 9712, 1150, 20780, 50259, 445
    ),
    Case(
        "24A",
        range(9, 25),
        range(14, 22),
        8578,
        None,
        9712,
        1150,
        20787,
        50259,
        445,
        False,
    ),
)


def literals(src):
    raw = (src / "Alias29CostLiteral.lean").read_bytes()
    assert (
        sha256(raw).hexdigest()
        == "ba8776678cfade5f7e1b5b74af31be0691f4dce42b5f4171c436e55e8864a4ce"
    )
    assert "def S : Nat := 2^192" in (src / "Alias29IntegerBase.lean").read_text()
    assert "def dyad (z : ℕ) := (z:ℚ)/S" in (src / "Alias29Point.lean").read_text()
    assert (src / "Alias29Pooled.lean").read_bytes() == receipt.E.data(
        "Alias29Pooled.lean"
    ).encode()
    records = re.findall(rb"\| (\d+),(\d+) => \((\d+),(\d+)\)", raw)
    weights = receipt.E.weights({(k, n) for k in range(3) for n in range(1, 29)})
    weights = {key: x * S / receipt.T for key, x in weights.items()}
    mean, direct, excess = {}, {}, {}
    theta = C / CUT
    assert 0 < theta < 1 and len(records) == 84
    for row in records:
        k, i, m, d = map(int, row)
        key = u, n = 16 << k, i + 1
        factor = weights[key] / (2**192 * u**n)
        a = mean[key] = factor * m
        f = direct[key] = factor * d
        excess[key] = min(a, f / theta, (1 - theta) * a + theta * f)
        assert 0 <= excess[key] <= a
    assert mean.keys() == weights.keys() and len(mean) == 84
    for table, lower in ((mean, 2840308813), (direct, 1326651236)):
        scaled = sum(table.values()) * 10**11 / (S * U)
        assert lower <= scaled <= lower + 1
    print(
        "Old mean and direct",
        receipt.upper(sum(mean.values())),
        receipt.upper(sum(direct.values())),
    )
    return weights, mean, excess


REPAIRS = {
    9712: ("Rw", Q("1069.202906"), 1144),
    9623: ("Rp", receipt.PAID, receipt.LATE),
    9631: ("Ra", Q("1069.202906"), receipt.LATE),
}
TAILS = {982: 92, 1090: 168, 1150: 168}


def check_repair():
    assert receipt.PAID == Q("1064.010591209")
    assert receipt.LATE == Q(1139739434, 1 << 20)
    amounts = {}
    for limit, (name, retained, late) in REPAIRS.items():
        raw = retained + Q("0.123") + receipt.INTERIOR + late + Q("9.199")
        scaled = receipt.REL * receipt.PAIRED + S * raw
        assert ceil(scaled) == limit
        amounts[limit] = Q(receipt.upper(scaled))
        print("Repair", name, receipt.upper(scaled), "<=", limit)
    assert receipt.EXCESS + amounts[9712] == Q("18902.764201123") <= 18903
    for limit, tail in TAILS.items():
        cost = receipt.high(109, tail)
        assert cost <= min(1090, limit)
        print("High", tail, receipt.upper(cost), "<=", limit)
    return amounts


def check_rows(label, ell, mean, high, pairs):
    assert 0 <= ell <= mean <= S * 40000
    assert 0 <= high <= 1150 and ell + 1 + high <= 22400
    k = (1 + Q(1, U)) / (2 * C * U)
    assert ceil(k * (mean - ell) ** 2) == pairs
    assert receipt.RESERVE <= 1
    margins = []
    for t, off, fire in zip(trial.RATES, trial.OFFSETS, trial.FIRE, strict=True):
        r = Q(t, 1000)
        assert 1 <= r and 2 * k * r * mean < 1
        d = CUT if off is None else Q(off, 1000)
        assert 0 < d <= CUT
        m = max(C - CUT, r * 40000 / U)
        assert m == r / 25
        shift = (m * m + U * (m - C + d) ** 2) / (4 * d)
        extra = Q(36, 100) * (CUT / d - 1) * r * 19573
        available = 20000 * r + 1150 * r * r + shift + extra + fire
        need = ell * r + 1 + (high + pairs) * r * r
        assert need <= available
        assert r * 40000 + 1 + r * r * 3200 + fire <= U / (4 * S)
        margins.append((available - need) // 1)
    assert len(margins) == 9
    print(label, "L M B P", ell, mean, high, pairs, "margins", *margins)


def run(src, grid):
    weights, old_mean, old_excess = literals(src)
    if grid is not None:
        values = receipt.check_grid(grid, receipt.EXCESS_GRID, receipt.EXCESS)
    repair = check_repair()
    for case in CASES:
        keys = case.selected()
        assert len(keys) == int(case.label[:2]) and keys <= old_mean.keys()
        if grid is not None:
            e, m = (sum(weights[k] * values[k][i] for k in keys) for i in (0, 1))
            assert ceil(e) == case.sel_excess
            if case.sel_mean is not None:
                assert ceil(m) == case.sel_mean
            print(
                case.label,
                "grid",
                receipt.upper(e),
                receipt.upper(m) if case.sel_mean is not None else "-",
            )
        other = old_mean.keys() - keys
        table = old_excess if case.use_direct else old_mean
        rest = sum(table[k] for k in other)
        linear = (
            sum(old_mean[k] for k in other)
            if case.sel_mean is not None
            else sum(old_mean.values())
        )
        print(
            case.label,
            "literal contributions",
            receipt.upper(rest),
            receipt.upper(linear),
        )
        assert case.repair + case.sel_excess + ceil(rest) <= case.excess
        assert case.repair + (case.sel_mean or 0) + ceil(linear) <= case.mean
        if grid is not None:
            # Round the grid and repair terms upward to nine decimals,
            # the unselected contribution upward to a whole unit.
            gap = case.excess - (repair[case.repair] + Q(receipt.upper(e)) + ceil(rest))
            assert gap >= 0
            print(case.label, "grid plus rounded complement slack", receipt.upper(gap))
        print(case.label, "inputs", REPAIRS[case.repair][0], TAILS[case.high])
        check_rows(case.label, case.excess, case.mean, case.high, case.pairs)

    print("Raw inputs Rw", TAILS[1150])
    check_rows("Raw", 18903, 40000 * S, 1150, 747)
    for label, limit, high in (
        ("13", 9631, 982),
        ("16E", 9631, 1090),
        ("16E", 9712, 982),
    ):
        case = next(c for c in CASES if c.label == label)
        assert case.repair == 9623
        # A common increase of L and M preserves the bound on pairs.
        delta = limit - case.repair
        name = label + "-" + REPAIRS[limit][0]
        print(name, "tail", TAILS[high], "delta", delta)
        check_rows(name, case.excess + delta, case.mean + delta, high, case.pairs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", type=Path, help="CandidateOrdinaryTables.txt")
    parser.add_argument(
        "--src", type=Path, help="also check the pinned Lean row and fuel literals"
    )
    args = parser.parse_args()
    if args.src:
        trial.check_source(args.src)
    run(args.src or Path(__file__).resolve().parents[3] / "src", args.grid)
