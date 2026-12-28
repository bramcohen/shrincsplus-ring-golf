"""Assemble the low terminal checks without evaluating any digits again."""

NS = "Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal"


def cases():
    out = [
        "import LateDirectFourthLow",
        "import LateDirectFourthHigh",
    ]
    for c in range(3):
        for part in ("Low", "High"):
            out.append(f"import LateDirectAtom{part}{c}")
    out.extend([
        "",
        f"namespace {NS}",
        "open _root_.Uniform2754.LateProduct.Fast.Bank",
        "open _root_.Uniform2754.LateProduct.Fast.Bank.TermRows",
        "noncomputable section",
        "set_option maxHeartbeats 1800000",
        "set_option maxRecDepth 14000",
        "",
    ])
    for c in range(4):
        name = "fourth" if c == 3 else f"atom{c}"
        digit = "TermRows.last" if c == 3 else f"(Atoms.digit Atoms.concrete {c})"
        out.extend([
            f"theorem passed{c} (i : Bool) (d : Nat) (h : d < 9) :",
            f"    TermRows.test detailTable poolTable {digit} {c} i d = true := by",
            "  match d with",
        ])
        for d in range(9):
            out.extend([
                f"  | {d} =>",
                "    cases i",
                f"    · exact {name}_{d}_false",
                f"    exact {name}_{d}_true",
            ])
        out.extend(["  | n+9 => omega", ""])
    out.extend(["end", f"end {NS}"])
    return "\n".join(out)


def generate():
    out = [
        "import LateDirectTermValid",
        "import LateDirectAtomRead",
        "import LateDirectTermCases",
        *(f"import LateDirectAtomProof{c}" for c in range(3)),
        "",
        f"namespace {NS}",
        "open Ending _root_.Uniform2754.LateProduct.Fast",
        "noncomputable section",
        "set_option maxHeartbeats 1800000",
        "set_option maxRecDepth 14000",
        "",
        "theorem terminal_valid : TermValid Bank.detailTable Bank.poolTable := by",
        "  intro f h",
        "  interval_cases f",
    ]
    for c in range(3):
        out.append(f"  · exact ⟨_, AffineRows.correct (D := Bank.Atoms.concrete) (c := {c}) (by decide) AffineRows.agrees{c}, passed{c}⟩")
    out.extend([
        "  · exact ⟨_,last_correct,passed3⟩",
        "",
        "end",
        f"end {NS}",
    ])
    return "\n".join(out)


if __name__ == "__main__":
    import sys
    print(cases() if "--cases" in sys.argv else generate())
