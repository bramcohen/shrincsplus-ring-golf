"""Generate src/Uniform2752SweepWaveBooks.lean for q = 46..73.

Packages all 28 high-load Wave.Cyclic.Book witnesses into one module using
ImageStreamCodec2752 (LZ77 + RFC 1924 Base85) + `eval%`, verified by a single
hoisted `decide +kernel` theorem, reusing `cap46..cap73` and `valid46..valid73`
from `Alias29WaveNumbers.lean`.
"""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "docs" / "reduction" / "scripts"
sys.path.insert(0, str(SCRIPTS))
sys.path.insert(0, str(ROOT / "generators"))
import Uniform2754WorkerThreeEarlyWave as W  # noqa: E402
import image_streams_2752 as ISC  # noqa: E402


def main() -> None:
    ud_buf = bytearray()
    len_buf = bytearray()
    b_bufs = [bytearray(), bytearray()]
    b_counts = [0, 0]
    for idx, q in enumerate(range(46, 74)):
        u, d, rows = W.book(q)
        assert len(rows) == 44
        ud_buf.extend(u.to_bytes(92, "little"))
        ud_buf.extend(d.to_bytes(92, "little"))
        part = 0 if idx < 14 else 1
        for a, b in rows:
            assert len(a) == 0
            assert len(b) < 256
            len_buf.append(len(b))
            for x in b:
                b_bufs[part].extend(x.to_bytes(2, "little"))
                b_counts[part] += 1

    e_ud = ISC.encode(bytes(ud_buf))
    e_len = ISC.encode(bytes(len_buf))
    e_b0 = ISC.encode(bytes(b_bufs[0]))
    e_b1 = ISC.encode(bytes(b_bufs[1]))
    assert ISC.decode(e_ud) == bytes(ud_buf)
    assert ISC.decode(e_len) == bytes(len_buf)
    assert ISC.decode(e_b0) == bytes(b_bufs[0])
    assert ISC.decode(e_b1) == bytes(b_bufs[1])
    for s in (e_ud, e_len, e_b0, e_b1):
        assert '"' not in s and "\\" not in s

    caps_list = ",".join(f"cap{q}" for q in range(46, 74))

    lines: list[str] = [
        "import Lean.ToExpr",
        "import ImageStreamCodec2752",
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
        "namespace FastLit",
        "open Lean",
        "scoped instance (priority := high) natToExpr : ToExpr Nat where",
        "  toTypeExpr := .const ``Nat []",
        "  toExpr n := mkRawNatLit n",
        "scoped instance bookDataToExpr : ToExpr BookData where",
        "  toTypeExpr := .const ``BookData []",
        "  toExpr b := mkAppN (.const ``BookData.mk []) #[toExpr b.q, toExpr b.z, toExpr b.u, toExpr b.d, toExpr b.xs]",
        "end FastLit",
        "",
        f'private def udStream : String := "{e_ud}"',
        f'private def lenStream : String := "{e_len}"',
        f'private def b0Stream : String := "{e_b0}"',
        f'private def b1Stream : String := "{e_b1}"',
        "",
        "private def unpackRows : List ℕ → List ℕ → List (List ℕ × List ℕ) × List ℕ",
        "  | [], bs => ([], bs)",
        "  | k :: ks, bs =>",
        "    let more := unpackRows ks (bs.drop k)",
        "    (([], bs.take k) :: more.1, more.2)",
        "",
        "private def unpackBooks : ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List BookData",
        "  | _, [], _, _, _ => []",
        "  | q, z :: zs, u :: d :: uds, ls, bs =>",
        "    let r := unpackRows (ls.take 44) bs",
        "    ⟨q, z, u, d, r.1⟩ :: unpackBooks (q + 1) zs uds (ls.drop 44) r.2",
        "  | _, _, _, _, _ => []",
        "",
        "open scoped FastLit in",
        "def books : List BookData := eval%",
        f"  unpackBooks 46 [{caps_list}]",
        "    (Alias29.Streams.decode udStream (List.replicate 56 92))",
        "    (Alias29.Streams.decode lenStream (List.replicate 1232 1))",
        f"    (Alias29.Streams.decode b0Stream (List.replicate {b_counts[0]} 2) ++",
        f"     Alias29.Streams.decode b1Stream (List.replicate {b_counts[1]} 2))",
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
    ]
    for q in range(46, 74):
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
