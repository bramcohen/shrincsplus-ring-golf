"""Generate Uniform2752SweepDonorCert{16,32,64}.lean verifying checkTripleSelection
and checkTripleTransferDAG for all 78 x 8 = 624 (k, q, e) sweep triples.

Packs only the 47-byte `(P[0..45], g)` payload per triple via ImageStreamCodec2752
(LZ77 + RFC 1924 Base85) and reconstructs all `EarlyRootData` and `rho88` entries
via `eval% SweepCertGen.buildAllCerts`.
"""

import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "docs" / "reduction" / "scripts"
sys.path.insert(0, str(SCRIPTS))
sys.path.insert(0, str(ROOT / "generators"))
import Uniform2754WorkerThreeEarlyRates as R  # noqa: E402
import Uniform2754WorkerThreeEarlyWave as W  # noqa: E402
import Uniform2754WorkerThreeRetainedH12752 as H  # noqa: E402
import image_streams_2752 as ISC  # noqa: E402

CONFIGS = {
    16: (0, 23, 69, "SweepDonorCert16", "SweepDirected16"),
    32: (1, 27, 73, "SweepDonorCert32", "SweepDirected32"),
    64: (2, 28, 74, "SweepDonorCert64", "SweepDirected64"),
}


def ceildiv(a: int, b: int) -> int:
    return (a + b - 1) // b


def upper_root24(a: int, b: int, k: int) -> int:
    if a == 0:
        return 0
    h = 0
    for j in range(24):
        cand = h + (1 << (23 - j))
        if (cand ** k) * b < a:
            h = cand
    return h + 1


def complete88(height: int, r: int) -> int:
    if height == 1:
        return ceildiv((1 << 88) * r, 2048)
    a, b = 0, 1
    for _ in range(height):
        a, b = (
            r * r * r * b * b + 2 * r * r * a * b * 2048 + a * a * 2048 ** 3,
            2048 * 2048 * r * b * b,
        )
    return ceildiv((1 << 88) * a, b)


def verify_and_pack(width: int) -> tuple[str, int]:
    k, count, _cut, _mod_name, _dir_mod = CONFIGS[width]
    buf = bytearray()
    for idx in range(count):
        q = 46 + idx
        deg = 4 if q <= 51 else 3 if q <= 60 else 2
        cov = W.coverage(q)
        for e in H.OLD:
            P, _, g, rho = R.prices(width, q, e)
            assert len(P) == 46
            assert all(0 <= x < 256 for x in P), f"P out of byte range at ({width},{q},{e})"
            assert 0 <= g < 256, f"g out of byte range at ({width},{q},{e})"
            rho88_ref = [-(-x >> 24) for x in rho]
            # Verify exact match of SweepCertGen reconstruction
            for t in range(36):
                r = max(P[t : t + 10])
                c = cov[t]
                A_ref, _ = R.selection(r, deg, c)
                M = R.moments(r)[deg]
                Y = r * (2048 ** (deg - 1)) * (c ** deg) if c > 0 else 0
                N = M + 5 * Y
                denom = (2048 * c) ** deg
                if c == 0 or N >= denom:
                    assert list(A_ref) == [0] * 8
                    assert rho88_ref[t] == (1 << 88)
                else:
                    one, maxima = R.ratios(r, deg)
                    h_gen = 0
                    for kk, rat in enumerate(maxima, 1):
                        a = rat.numerator * (R.SHIFT * M) ** kk
                        b = rat.denominator * N
                        if h_gen ** kk * b < a:
                            h_gen = upper_root24(a, b, kk)
                    A_gen = [ceildiv(h_gen * v, M) for v in one] + [ceildiv((1 << 23) * Y, N)]
                    assert A_gen == list(A_ref), f"A mismatch at ({width},{q},{e},{t})"
                    assert ceildiv(N * (1 << 88), denom) == rho88_ref[t]
            for t in range(36, 44):
                r = max(P[t + 2 : 46])
                tail = (r * (1 << 88) + 2047) // 2048 if t == 43 else complete88(44 - t, r)
                rho88_gen = ceildiv((P[t] + P[t + 1]) * (1 << 88) + tail * 2048, 2048)
                assert rho88_gen == rho88_ref[t], f"late rho88 mismatch at ({width},{q},{e},{t})"
            buf.extend(P)
            buf.append(g)
    raw = bytes(buf)
    assert len(raw) == count * 8 * 47
    encoded = ISC.encode(raw)
    assert ISC.decode(encoded) == raw
    assert '"' not in encoded and "\\" not in encoded
    return encoded, count * 8


def emit_width(width: int) -> Path:
    k, count, cut, mod_name, dir_mod = CONFIGS[width]
    encoded, n_triples = verify_and_pack(width)
    lines: list[str] = [
        "import ImageStreamCodec2752",
        "import Uniform2752SweepCertGen",
        "import Uniform2752SweepTransferGraph",
        f"import Uniform2752{dir_mod}",
        "",
        "/-!",
        f"# Donor selection + transfer + late-forest certificates for width {width} (`k = {k}`, `q = 46..{cut - 1}`)",
        "",
        f"Regenerate with `python3 -IB generators/sweep_donor_certs_2752.py --width {width}`.",
        "-/",
        f"namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.{mod_name}",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepSelectionCert",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepTransferGraph",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepCertGen",
        "open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepCertGen.FastLit",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 200000",
        "",
        f'private def packedStream : String := "{encoded}"',
        "",
        "def allCerts : List (List TripleCertData) :=",
        f"  eval% buildAllCerts {k} 46 {count} (Alias29.Streams.decode packedStream (List.replicate {n_triples} 47))",
        "",
        "def rowCerts (idx : ℕ) : List TripleCertData :=",
        "  allCerts.getD idx []",
        "",
        f"theorem donor_certs_ok : ∀ i : Fin {count}, ∀ j : Fin 8,",
        "    let tr := (rowCerts i.val).getD j.val ⟨0, 46, 4, 1, [], 0, [], []⟩",
        f"    let sp := ({dir_mod}.rowParams i.val).getD j.val ⟨[], [], 0⟩",
        "    checkTripleSelection tr = true ∧ checkTripleTransferDAG tr sp = true := by",
        "  decide +kernel",
        "",
        "#print axioms donor_certs_ok",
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
