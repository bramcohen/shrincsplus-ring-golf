"""Deterministic B6-5a/b/c dead-entry and dead-file pruner for Uniform2754RimArithmetic*."""

import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"

PORT_BLOB_SHAS = {
    "src/Uniform2754RimArithmeticEndExact78Closed2752.lean": "90e50299d4c9",
    "src/Uniform2754RimArithmeticEndIntervalAggregate.lean": "e89bd3263d",
    "src/Uniform2754RimArithmeticEndIntervalResult.lean": "f64ac2905567",
    "src/Uniform2754RimArithmeticFusionDepotLate34Closed2752.lean": "c5e8432d49a9",
    "src/Uniform2754RimArithmeticFusionDepotEarly34Closed2752.lean": "149b84ac7704",
    "src/Uniform2754RimArithmeticFusionEarly34DataClosed2752.lean": "f8af04fdb19f",
}

MAIN_BLOB_SHAS = {
    "src/Uniform2754RimArithmetic.lean": "89aed93233",
    "src/Uniform2754RimArithmeticEndIntervalRadius.lean": "ce6da0886e",
    "src/Uniform2754RimArithmeticEndIntervalChecked.lean": "973514fdc7",
}

DELETED_FILES = [
    "src/Uniform2754RimArithmeticMarginCheck.lean",
    "src/Uniform2754RimArithmeticMargin.lean",
    "src/Uniform2754RimArithmeticEndIntervalFresh28.lean",
    "src/Uniform2754RimArithmeticEndIntervalOnly28.lean",
    "src/Uniform2754RimArithmeticFusionLate34DataClosed2752.lean",
    "src/Uniform2754RimArithmeticEndIntervalGrid34Closed2752.lean",
    "src/ShrinkDepot2752.lean",
]


def load_base_text(rel_path: str) -> str:
    """Load the unpruned base source from git (origin/main or origin/bramcohen/astra-w20-port-rim / a57edc0658)."""
    candidates = [
        "origin/main",
        "origin/bramcohen/astra-w20-port-rim",
        "a57edc065863c92784bacaa77ebf463b27a0b992",
    ]
    expected_prefix = PORT_BLOB_SHAS.get(rel_path) or MAIN_BLOB_SHAS.get(
        rel_path
    )
    for rev in candidates:
        r = subprocess.run(
            ["git", "rev-parse", "--verify", "--quiet", f"{rev}:{rel_path}"],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        if r.returncode == 0:
            blob_sha = r.stdout.strip()
            if expected_prefix and not blob_sha.startswith(expected_prefix):
                continue
            return subprocess.check_output(
                ["git", "cat-file", "blob", blob_sha], cwd=ROOT
            ).decode("utf-8")
    raise RuntimeError(f"Could not find base blob for {rel_path}")


def drop_lines_1idx(text: str, drop_set: set[int]) -> str:
    lines = text.splitlines(keepends=True)
    return "".join(ln for idx, ln in enumerate(lines, 1) if idx not in drop_set)


def eval_entry_expr(expr: str) -> int:
    s = expr.strip()
    if s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    if "*" not in s:
        return int(s, 0)
    lhs, rhs = [p.strip() for p in s.split("*", 1)]
    base, exp = [p.strip() for p in rhs.split("^", 1)]
    return int(lhs, 0) * (int(base, 0) ** int(exp, 0))


def build_pruned_files() -> dict[str, str]:
    out: dict[str, str] = {}

    # 1. Uniform2754RimArithmetic.lean: drop line 1 (import MarginCheck) and lines 65..79 (MixedAccuracy + transfer_le_of_accuracy)
    ra_base = load_base_text("src/Uniform2754RimArithmetic.lean")
    assert len(ra_base.splitlines()) == 84
    out["src/Uniform2754RimArithmetic.lean"] = drop_lines_1idx(
        ra_base, {1, *range(65, 80)}
    )

    # 2. Uniform2754RimArithmeticEndExact78Closed2752.lean: keep 411 live entries, zero 2,749 unread entries
    c78_base = load_base_text(
        "src/Uniform2754RimArithmeticEndExact78Closed2752.lean"
    )
    c78_lines = c78_base.splitlines(keepends=True)
    assert len(c78_lines) == 3177
    c, h, live_e, dead_e = 0, 0, 0, 0
    rewritten = list(c78_lines[:7])
    for ln in c78_lines[7:3167]:
        if ln.startswith("  [") and not (c == 0 and h == 0):
            c += 1
            h = 0
        if (h <= 2) or (c < 6 and c + h <= 34):
            live_e += 1
            rewritten.append(ln)
        else:
            dead_e += 1
            m = re.match(r"^(\s*\[?)(.*?)(\]*,?\n)$", ln)
            assert m, f"Unexpected line format: {ln!r}"
            rewritten.append(f"{m.group(1)}0{m.group(3)}")
        h += 1
    assert (c, h, live_e, dead_e) == (78, 1, 411, 2749)
    rewritten.extend(c78_lines[3167:])
    out["src/Uniform2754RimArithmeticEndExact78Closed2752.lean"] = "".join(
        rewritten
    )

    # 3. Uniform2754RimArithmeticEndIntervalAggregate.lean: drop line 1 (import Only28), lines 72..77 (aggregate28), line 79 (#print axioms aggregate28)
    agg_base = load_base_text(
        "src/Uniform2754RimArithmeticEndIntervalAggregate.lean"
    )
    assert len(agg_base.splitlines()) == 80
    out["src/Uniform2754RimArithmeticEndIntervalAggregate.lean"] = (
        drop_lines_1idx(agg_base, {1, *range(72, 78), 79})
    )

    # 4. Uniform2754RimArithmeticEndIntervalRadius.lean: drop lines 73..78 (aggregateRadius28), line 80 (#print axioms aggregateRadius28)
    rad_base = load_base_text(
        "src/Uniform2754RimArithmeticEndIntervalRadius.lean"
    )
    assert len(rad_base.splitlines()) == 81
    out["src/Uniform2754RimArithmeticEndIntervalRadius.lean"] = drop_lines_1idx(
        rad_base, {*range(73, 79), 80}
    )

    # 5. Uniform2754RimArithmeticEndIntervalChecked.lean: drop lines 20..24 (checked28), line 31 (#print axioms checked28)
    chk_base = load_base_text(
        "src/Uniform2754RimArithmeticEndIntervalChecked.lean"
    )
    assert len(chk_base.splitlines()) == 33
    out["src/Uniform2754RimArithmeticEndIntervalChecked.lean"] = (
        drop_lines_1idx(chk_base, {*range(20, 25), 31})
    )

    # 6. Uniform2754RimArithmeticEndIntervalResult.lean: drop lines 33..42, 56, 65..72, 75, 79, 81 (keep agrees28 at 55, 78!)
    res_base = load_base_text(
        "src/Uniform2754RimArithmeticEndIntervalResult.lean"
    )
    assert len(res_base.splitlines()) == 82
    out["src/Uniform2754RimArithmeticEndIntervalResult.lean"] = drop_lines_1idx(
        res_base, {*range(33, 43), 56, *range(65, 73), 75, 79, 81}
    )

    # 7. Uniform2754RimArithmeticFusionDepotLate34Closed2752.lean: inline ClosedLate34.n=34, ClosedLate34.w=1024 and drop Late34Data import
    dep_late_base = load_base_text(
        "src/Uniform2754RimArithmeticFusionDepotLate34Closed2752.lean"
    )
    assert len(dep_late_base.splitlines()) == 18
    out["src/Uniform2754RimArithmeticFusionDepotLate34Closed2752.lean"] = (
        "import Uniform2754RimArithmeticFusionChain\n"
        "namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34\n"
        "def n := 34\n"
        "def w := 1024\n"
        "namespace Depot\n"
        "set_option maxHeartbeats 32000000\n"
        "set_option maxRecDepth 30000\n"
        "set_option exponentiation.threshold 4096\n"
        "def domain : Rows := [((0, 0),[]),\n"
        "((0, 1),[]),\n"
        "((0, 2),[]),\n"
        "((1, 1),[]),\n"
        "((1, 2),[]),\n"
        "((2, 2),[])]\n"
        "def table : Moments := trim n\n"
        "def demand : Need := (fun _ _ => True)\n"
        "def store : Shelf := shelf n w table\n"
        "theorem available : ∀ z ∈ domain, ∀ j ≤ n, shelf n w table z.1 j = store z.1 j := fun _ _ _ _ => rfl\n"
        "#print axioms available\n"
        "end Depot\n"
        "end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34\n"
    )

    # 8. Uniform2754RimArithmeticFusionDepotEarly34Closed2752.lean: drop line 1 (import EndIntervalGrid34Closed2752)
    dep_early_base = load_base_text(
        "src/Uniform2754RimArithmeticFusionDepotEarly34Closed2752.lean"
    )
    assert len(dep_early_base.splitlines()) == 21
    out["src/Uniform2754RimArithmeticFusionDepotEarly34Closed2752.lean"] = (
        drop_lines_1idx(dep_early_base, {1})
    )

    # 9. Uniform2754RimArithmeticFusionEarly34DataClosed2752.lean: drop lines 1, 3, 10, 293..663 (keep grid, n, w)
    early_base = load_base_text(
        "src/Uniform2754RimArithmeticFusionEarly34DataClosed2752.lean"
    )
    assert len(early_base.splitlines()) == 664
    out["src/Uniform2754RimArithmeticFusionEarly34DataClosed2752.lean"] = (
        drop_lines_1idx(early_base, {1, 3, 10, *range(293, 664)})
    )

    return out


def verify_pruned(expected: dict[str, str]) -> None:
    forbidden_re = re.compile(r"\b(sorry|axiom|native_decide)\b")
    for rel, content in expected.items():
        path = ROOT / rel
        assert path.exists(), f"Missing {rel}"
        actual = path.read_text(encoding="utf-8")
        assert actual == content, f"Content mismatch in {rel}"
        # Allow `#print axioms` by masking `#print axioms` before checking `axiom`
        cleaned = actual.replace("#print axioms", "")
        assert not forbidden_re.search(cleaned), f"Forbidden token in {rel}"

    for rel in DELETED_FILES:
        assert not (ROOT / rel).exists(), f"Deleted file still exists: {rel}"

    # Verify candidate78 411 live values match original bit-for-bit and 2,749 dead values == 0
    c78_orig_lines = load_base_text(
        "src/Uniform2754RimArithmeticEndExact78Closed2752.lean"
    ).splitlines(keepends=True)[7:3167]
    c78_new_lines = expected[
        "src/Uniform2754RimArithmeticEndExact78Closed2752.lean"
    ].splitlines(keepends=True)[7:3167]
    assert len(c78_orig_lines) == len(c78_new_lines) == 3160

    c, h, live_checked, dead_checked = 0, 0, 0, 0
    for orig_ln, new_ln in zip(c78_orig_lines, c78_new_lines, strict=True):
        if orig_ln.startswith("  [") and not (c == 0 and h == 0):
            c += 1
            h = 0
        m_o = re.match(r"^(\s*\[?)(.*?)(\]*,?\n)$", orig_ln)
        m_n = re.match(r"^(\s*\[?)(.*?)(\]*,?\n)$", new_ln)
        assert m_o and m_n
        v_o = eval_entry_expr(m_o.group(2))
        v_n = eval_entry_expr(m_n.group(2))
        if (h <= 2) or (c < 6 and c + h <= 34):
            assert v_n == v_o, f"Live mismatch at ({c}, {h})"
            live_checked += 1
        else:
            assert v_n == 0, f"Dead cell non-zero at ({c}, {h})"
            dead_checked += 1
        h += 1
    assert (live_checked, dead_checked) == (411, 2749)

    total_written = sum(len(v.encode("utf-8")) for v in expected.values())
    print(
        f"CHECK PASS: 9 pruned files verified ({total_written:,} B), "
        f"7 dead files absent, candidate78 411/3160 live bit-identical & 2749/3160 zeroed."
    )


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    if not (args.write or args.check):
        ap.error("Specify --write and/or --check")

    expected = build_pruned_files()
    if args.write:
        for rel, content in expected.items():
            (ROOT / rel).write_text(content, encoding="utf-8")
        for rel in DELETED_FILES:
            p = ROOT / rel
            if p.exists():
                p.unlink()
    if args.check:
        verify_pruned(expected)
    return 0


if __name__ == "__main__":
    sys.exit(main())
