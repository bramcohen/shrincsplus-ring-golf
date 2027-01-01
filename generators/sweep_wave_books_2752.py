"""Generate src/Uniform2752SweepWaveBooks.lean for q = 46..73.

Packages all 28 high-load Wave.Cyclic.Book witnesses into one module verified
by a single hoisted `decide +kernel` theorem, reusing `cap46..cap73` and
`valid46..valid73` from `Alias29WaveNumbers.lean`.
"""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "docs" / "reduction" / "scripts"
sys.path.insert(0, str(SCRIPTS))
import Uniform2754WorkerThreeEarlyWave as W  # noqa: E402


def fmt_hex(n: int) -> str:
    return "0" if n == 0 else hex(n)


def main() -> None:
    lines: list[str] = [
        "import Uniform2752LargeFirstCheck",
        "import Uniform2752InteriorBandWaveCoverage",
        "",
        "/-!",
        "# Certified `Wave.Cyclic.Book` witnesses for `q = 46..73` (`Sweep` `3.1.2.3`)",
        "",
        "Regenerate with `python3 -IB generators/sweep_wave_books_2752.py`.",
        "-/",
        "namespace Short2755.Primary.RootGame.Alias29.Contacts.SweepWaveBooks",
        "open Wave Wave.Cyclic",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 200000",
        "",
        "structure BookData where",
        "  q : ℕ",
        "  z : ℕ",
        "  u : ℕ",
        "  d : ℕ",
        "  xs : List (List ℕ × List ℕ)",
        "",
        "def books : List BookData := [",
    ]
    for idx, q in enumerate(range(46, 74)):
        u, d, rows = W.book(q)
        rows_strs = []
        for a, b in rows:
            a_s = "[" + ",".join(fmt_hex(x) for x in a) + "]"
            b_s = "[" + ",".join(fmt_hex(x) for x in b) + "]"
            rows_strs.append(f"({a_s},{b_s})")
        comma = "," if idx + 1 < 28 else ""
        lines.append(f"  ⟨{q}, cap{q}, {fmt_hex(u)}, {fmt_hex(d)}, [{','.join(rows_strs)}]⟩{comma}")
    lines.extend([
        "]",
        "",
        "def bookOf (q : ℕ) : BookData :=",
        "  books.getD (q - 46) ⟨46, cap46, 0, 0, []⟩",
        "",
        "private theorem all_scans_ok :",
        "    books.all (fun b => good b.q b.z b.u b.d b.xs) = true := by",
        "  decide +kernel",
        "",
        "theorem book_valid_q (q : ℕ) (hlo : 46 ≤ q) (hhi : q < 74) :",
        "    (bookOf q).q = q ∧ Wave.valid q (bookOf q).z ∧",
        "    Wave.Cyclic.Book q (bookOf q).z (bookOf q).u (bookOf q).d := by",
        "  have hall := List.all_eq_true.mp all_scans_ok",
        "  have hq : q = 46 ∨ q = 47 ∨ q = 48 ∨ q = 49 ∨ q = 50 ∨ q = 51 ∨ q = 52 ∨",
        "      q = 53 ∨ q = 54 ∨ q = 55 ∨ q = 56 ∨ q = 57 ∨ q = 58 ∨ q = 59 ∨",
        "      q = 60 ∨ q = 61 ∨ q = 62 ∨ q = 63 ∨ q = 64 ∨ q = 65 ∨ q = 66 ∨",
        "      q = 67 ∨ q = 68 ∨ q = 69 ∨ q = 70 ∨ q = 71 ∨ q = 72 ∨ q = 73 := by omega",
        "  rcases hq with " + " | ".join(["rfl"] * 28),
    ])
    for idx, q in enumerate(range(46, 74)):
        lines.append(
            f"  · exact ⟨rfl, valid{q}, witnessed (hall (bookOf {q}) (by decide))⟩"
        )
    lines.extend([
        "",
        "#print axioms book_valid_q",
        "end Short2755.Primary.RootGame.Alias29.Contacts.SweepWaveBooks",
        "",
    ])
    out = ROOT / "src" / "Uniform2752SweepWaveBooks.lean"
    out.write_text("\n".join(lines), encoding="utf-8")
    print(f"Wrote {out} ({out.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
