"""Generate Uniform2752SweepDirected{16,32,64}.lean (3.1.3 + 3.1.4 via LawBox + 2^200 DP).

Packs only the 47-byte `(P[0..45], g)` payload per triple via ImageStreamCodec2752
(LZ77 + RFC 1924 Base85) and derives all `SweepParams` `(Pblk[0..10], rho88[0..43], g)`
via `eval% SweepCertGen.buildAllParams`.
"""

import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "docs" / "reduction" / "scripts"
sys.path.insert(0, str(SCRIPTS))
sys.path.insert(0, str(ROOT / "generators"))
import Uniform2754WorkerThreeRetainedH12752 as H  # noqa: E402
import image_streams_2752 as ISC  # noqa: E402

CONFIGS = {
    16: (0, 23, 69, "SweepDirected16"),
    32: (1, 27, 73, "SweepDirected32"),
    64: (2, 28, 74, "SweepDirected64"),
}


def emit_width(width: int) -> Path:
    k, count, cut, mod_name = CONFIGS[width]
    buf = bytearray()
    for idx in range(count):
        q = 46 + idx
        for e in H.OLD:
            rates, _, guard, rho = H.early.rates.prices(width, q, e)
            assert len(rates) == 46
            assert all(0 <= x < 256 for x in rates)
            assert 0 <= guard < 256
            assert len(rho) == 44
            buf.extend(rates)
            buf.append(guard)
    raw = bytes(buf)
    n_triples = count * 8
    assert len(raw) == n_triples * 47
    encoded = ISC.encode(raw)
    assert ISC.decode(encoded) == raw
    assert '"' not in encoded and "\\" not in encoded

    lines: list[str] = [
        "import ImageStreamCodec2752",
        "import Uniform2752SweepDirected",
        "import Uniform2752SweepCertGen",
        "",
        "/-!",
        f"# Directed 8-bracket sweep certificate for width {width} (`k = {k}`, `q = 46..{cut - 1}`)",
        "",
        f"Regenerate with `python3 -IB generators/sweep_directed_2752.py --width {width}`.",
        "-/",
        f"namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.{mod_name}",
        "open Short2755.Primary.RootGame.Alias29.Reentry",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDirected",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepCertGen",
        "open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepCertGen.FastLit",
        "open _root_.Short2755.Primary.Grid.Join.CoverageSplit.Rare (fast fastEq)",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 200000",
        "",
        f'private def packedStream : String := "{encoded}"',
        "",
        "def allRows : List (List SweepParams) :=",
        f"  eval% buildAllParams {k} 46 {count} (Alias29.Streams.decode packedStream (List.replicate {n_triples} 47))",
        "",
        "def rowParams (idx : ℕ) : List SweepParams :=",
        "  allRows.getD idx []",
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
        f"private theorem directed_ok : ∀ i : Fin {count},",
        f"    let r := checkRowBrackets ({k} : Fin 3) (46 + i.val) (rowParams i.val)",
        f"    r.1 = true ∧ W ({k} : Fin 3) (46 + i.val) * (fastCharge (46 + i.val) +",
        f"      (r.2 : ℚ) / ((2^200 * {width}^(46 + i.val) : ℕ) : ℚ)) ≤",
        f"      (sweepTicks ({k} : Fin 3) (46 + i.val) : ℚ) := by",
        "  decide +kernel",
        "",
        f"theorem row_checked (q : ℕ) (lo : 46 ≤ q) (hi : q < edgeCut ({k} : Fin 3)) :",
        f"    let r := checkRowBrackets ({k} : Fin 3) q (rowParams (q - 46))",
        f"    r.1 = true ∧ W ({k} : Fin 3) q * (MiddleBand.sweepCharge ({k} : Fin 3) q +",
        f"      (r.2 : ℚ) / ((2^200 * (16 * 2^({k} : Fin 3).val)^q : ℕ) : ℚ)) ≤",
        f"      (sweepTicks ({k} : Fin 3) q : ℚ) := by",
        f"  have cut : edgeCut ({k} : Fin 3) = {cut} := by decide +kernel",
        f"  let i : Fin {count} := ⟨q - 46, by omega⟩",
        "  have eq : 46 + i.val = q := Nat.add_sub_of_le lo",
        "  have h := directed_ok i",
        "  rw [charge_eq]",
        "  simpa only [eq, i] using h",
        "",
        f"#print axioms row_checked",
        f"end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.{mod_name}",
        "",
    ]
    out = ROOT / "src" / f"Uniform2752{mod_name}.lean"
    out.write_text("\n".join(lines), encoding="utf-8")
    print(f"Wrote {out} ({out.stat().st_size} bytes)")
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--width", type=int, choices=(16, 32, 64), nargs="+", default=[16, 32, 64])
    args = ap.parse_args()
    for w in args.width:
        emit_width(w)


if __name__ == "__main__":
    main()
