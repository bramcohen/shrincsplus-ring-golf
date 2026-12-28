"""Emit the affine row equalities and short terminal digit checks."""

from itertools import product
import sys

NS = "Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.AffineRows"
BANK = "Uniform2754.LateProduct.Fast.Bank"
OPTIONS = [
    "set_option maxRecDepth 65000",
    "set_option maxHeartbeats 300000000",
    "set_option exponentiation.threshold 2000000",
    "set_option Elab.async false",
    "",
]


def flags():
    return ("false", "true")


def certify(c):
    lines = [
        "import LateDirectAtomBank",
        "import LateDirectAtomRows",
        "",
        f"namespace {NS}",
        f"open _root_.{BANK}.Atoms",
        *OPTIONS,
    ]
    names = []
    for a, j, neg in product(flags(), repeat=3):
        if c < 1 and a == "true" or c < 2 and j == "true":
            continue
        name = f"bank{c}_{a}_{j}_{neg}"
        args = f"{c} {a} {j} {neg}"
        names.append(name)
        lines.extend([
            f"theorem {name} :",
            f"    list concrete {args} = rows {args} := by decide +kernel",
            "",
        ])
    lines.extend([
        f"theorem agrees{c} : Agrees concrete {c} := by",
        "  intro a j neg ha hj",
        "  cases a <;> cases j <;> cases neg <;>",
        "    simp_all only [Bool.false_eq_true, false_implies, true_implies,",
        "      " + ",\n      ".join(names) + "] <;> omega",
        "",
        f"end {NS}",
    ])
    return "\n".join(lines)


def tests(c, first, end):
    lines = [
        "import LateDirectAtomBank",
        "import LateDirectTables",
        "",
        f"namespace {BANK}.TermRows",
        *OPTIONS,
    ]
    for d in range(first, end):
        for i in flags():
            lines.extend([
                f"theorem atom{c}_{d}_{i} :",
                f"    test detailTable poolTable (Atoms.digit Atoms.concrete {c})",
                f"      {c} {i} {d} = true := by decide +kernel",
                "",
            ])
    lines.append(f"end {BANK}.TermRows")
    return "\n".join(lines)


if __name__ == "__main__":
    c = int(sys.argv[1])
    if c not in range(3):
        raise ValueError("Only terminal families zero through two use affine records")
    print(certify(c) if len(sys.argv) == 2 else tests(c, int(sys.argv[2]), int(sys.argv[3])))
