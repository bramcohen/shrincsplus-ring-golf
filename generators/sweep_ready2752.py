"""Generate Sweep16Ready2752.lean, Sweep32Ready2752.lean, and Sweep64Ready2752.lean.

Replays the eight OLD sweep brackets (bits=112, grid=176) from
docs/reduction/scripts/Uniform2754WorkerThreeRetainedH12752.py, verifies
v_top[c] >= v_bot[c] at every initial count c < 30 and checks the exact
weighted sweepTicks inequality before writing the Lean certificate.
"""

import argparse
from math import ceil, comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "docs" / "reduction" / "scripts"
sys.path.insert(0, str(SCRIPTS))
sys.path.insert(0, str(ROOT / "generators"))
import Uniform2754WorkerThreeRetainedH12752 as H  # noqa: E402
import image_streams_2752 as ISC  # noqa: E402

CONFIGS = {
    16: (0, 23, 69, "Sweep16", "21", "3.1.4.2"),
    32: (1, 27, 73, "Sweep32", "22", "3.1.4.3"),
    64: (2, 28, 74, "Sweep64", "23", "3.1.4.4"),
}


def compute_bracket_diffs(u: int, q: int) -> list[list[int]]:
    brackets: list[list[int]] = []
    for p, e in zip((0,) + H.OLD, H.OLD):
        rates, _, guard, rho = H.early.rates.prices(u, q, e)
        terminal = H.words.guardend(guard)

        def run_dp(bound: int, upper: bool) -> list[int]:
            layers = [H.block(u, b, bound, rates, rho, 112) for b in range(11)]
            sign = 1 if upper else -1
            v = [sign * ceil(sign * x * (1 << 176)) for x in terminal]
            for den, entries in reversed(layers):
                out = [0] * 30
                for (c, h), z in entries.items():
                    out[c] += v[h] * z
                v = [-sign * ((-sign * x) // den) for x in out]
            return v

        v_top = run_dp(e, True)
        v_bot = run_dp(p, False) if p else [0] * 30
        assert len(v_top) == 30 and len(v_bot) == 30
        assert all(vt >= vb for vt, vb in zip(v_top, v_bot)), (u, q, p, e)
        brackets.append([vt - vb for vt, vb in zip(v_top, v_bot)])
    return brackets


def fmt_nat(n: int) -> str:
    return "0" if n == 0 else hex(n)


def format_ready_lean(width: int, rows: list[list[list[int]]]) -> str:
    k, count, cut, name, entry_num, census_id = CONFIGS[width]
    flat = [x for bs in rows for vec in bs for x in vec]
    assert len(flat) == count * 8 * 30
    max_b = max(1, max((x.bit_length() + 7) // 8 for x in flat))
    per_chunk = 60000 // max_b
    chunks: list[tuple[int, str]] = []
    for start in range(0, len(flat), per_chunk):
        sub = flat[start : start + per_chunk]
        raw = b"".join(x.to_bytes(max_b, "little") for x in sub)
        enc = ISC.encode(raw)
        assert ISC.decode(enc) == raw
        assert '"' not in enc and "\\" not in enc
        chunks.append((len(sub), enc))

    chunk_defs = [f'private def chunk{i} : String := "{enc}"' for i, (_, enc) in enumerate(chunks)]
    decode_expr = " ++\n    ".join(
        f"Alias29.Streams.decode chunk{i} (List.replicate {cnt} {max_b})"
        for i, (cnt, _) in enumerate(chunks)
    )

    lines: list[str] = [
        "import Lean.ToExpr",
        "import ImageStreamCodec2752",
        "import Uniform2752LargePortTotals",
        "import Uniform2752MarkedSweep",
        "import Amount",
        "",
        "/-!",
        f"# Entry {entry_num} (`{census_id}`): `{name}`",
        "",
        f"Regenerate with `python3 -IB generators/sweep_ready2752.py --width {width}`.",
        "Input: `docs/reduction/scripts/Uniform2754WorkerThreeRetainedH12752.py` (OLD, bits 112, grid 176).",
        f"Replays the eight sweep brackets and initial binomial contraction for width {width}",
        f"(`k = {k}`, {count} live loads `46 ≤ q < {cut}`).",
        "-/",
        "",
        "set_option autoImplicit false",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 200000",
        "",
        "open Short2755.Primary.RootGame.Alias29.Reentry",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort",
        "open _root_.Short2755.Primary.Grid.Join.CoverageSplit.Rare (fast fastEq)",
        "",
        f"namespace Ready2752.{name}",
        "",
        "namespace FastLit",
        "open Lean",
        "scoped instance (priority := high) natToExpr : ToExpr Nat where",
        "  toTypeExpr := .const ``Nat []",
        "  toExpr n := mkRawNatLit n",
        "end FastLit",
        "",
        *chunk_defs,
        "",
        "private def reshape {α : Type} (w : ℕ) : ℕ → List α → List (List α)",
        "  | 0, _ => []",
        "  | h + 1, xs => xs.take w :: reshape w h (xs.drop w)",
        "",
        "open scoped FastLit in",
        "private def bracketDiffs : List (List (List ℕ)) := eval%",
        f"  reshape 8 {count} (reshape 30 {count * 8} (",
        f"    {decode_expr}))",
        "",
        "private def bracketContract (q : ℕ) (v : List ℕ) : ℕ :=",
        f"  (List.range 30).foldl (fun acc c => acc + fast q c * {width - 1} ^ (q - c) * v.getD c 0) 0",
        "",
        "private def rawSweepNum (q : ℕ) : ℕ :=",
        "  ((bracketDiffs.getD (q - 46) []).map (bracketContract q)).foldl (· + ·) 0",
        "",
        "private def fastCharge (q : ℕ) : ℚ :=",
        f"  let u := MiddleBand.width ({k} : Fin 3)",
        "  (fast q 30 : ℚ) / u^30 + (fast q 16 : ℚ) / (16*u)^16 +",
        "    10 * fast q 13 / (2048 : ℚ)^13 + 11 * fast q 15 / (1024 : ℚ)^15",
        "",
        "private theorem charge_eq (q : ℕ) :",
        f"    MiddleBand.sweepCharge ({k} : Fin 3) q = fastCharge q := by",
        "  unfold MiddleBand.sweepCharge fastCharge",
        "  simp_rw [fastEq]",
        "",
        "noncomputable def weightedUpper (q : ℕ) : ℚ :=",
        f"  W ({k} : Fin 3) q * (MiddleBand.sweepCharge ({k} : Fin 3) q +",
        f"    ((rawSweepNum q : ℕ) : ℚ) / ((2^176 * {width}^q : ℕ) : ℚ))",
        "",
        "set_option maxRecDepth 16000 in",
        "set_option maxHeartbeats 8000000 in",
        f"private theorem checkedRows : ∀ i : Fin {count},",
        f"    W ({k} : Fin 3) (46 + i.val) * (fastCharge (46 + i.val) +",
        f"      ((rawSweepNum (46 + i.val) : ℕ) : ℚ) / ((2^176 * {width}^(46 + i.val) : ℕ) : ℚ)) ≤",
        f"      (sweepTicks ({k} : Fin 3) (46 + i.val) : ℚ) := by",
        "  decide +kernel",
        "",
        "theorem checked :",
        f"    ∀ q : ℕ, 46 ≤ q → q < edgeCut ({k} : Fin 3) →",
        f"    weightedUpper q ≤ (sweepTicks ({k} : Fin 3) q : ℚ) := by",
        "  intro q lo hi",
        f"  have cut : edgeCut ({k} : Fin 3) = {cut} := by decide +kernel",
        f"  let i : Fin {count} := ⟨q - 46, by omega⟩",
        "  have eq : 46 + i.val = q := Nat.add_sub_of_le lo",
        "  unfold weightedUpper",
        "  rw [charge_eq]",
        "  simpa only [eq] using checkedRows i",
        "",
        f"end Ready2752.{name}",
        "",
        f"#print axioms Ready2752.{name}.checked",
        "",
    ]
    return "\n".join(lines)


def emit_file(width: int) -> Path:
    k, count, cut, name, entry_num, census_id = CONFIGS[width]
    weights = H.row_weights()
    caps = H.take(ROOT / "src", "PortTotals", "def sweepTicks ", "if q < 46", H.LENGTHS)[k]
    assert len(caps) == count

    rows: list[list[list[int]]] = []
    for idx in range(count):
        q = 46 + idx
        bs = compute_bracket_diffs(width, q)
        init = [comb(q, c) * (width - 1) ** (q - c) for c in range(30)]
        num = sum(sum(init[c] * b[c] for c in range(30)) for b in bs)
        w = weights[width, q]
        sp = H.spill(width, q, 30, 16)
        lhs = w * (sp + H.F(num, (1 << 176) * width**q))
        assert lhs <= caps[idx], (width, q, float(lhs), caps[idx])
        rows.append(bs)
    H.kernels.cache_clear()

    out_path = ROOT / "src" / f"{name}Ready2752.lean"
    out_path.write_text(format_ready_lean(width, rows), encoding="utf-8")
    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes)")
    return out_path


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--width", type=int, choices=(16, 32, 64), required=True)
    args = ap.parse_args()
    emit_file(args.width)


if __name__ == "__main__":
    main()
