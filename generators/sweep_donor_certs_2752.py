"""Generate Uniform2752SweepDonorCert{16,32,64}.lean verifying checkTripleSelection
and checkTripleTransferDAG for all 78 x 8 = 624 (k, q, e) sweep triples.
"""

import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "docs" / "reduction" / "scripts"
sys.path.insert(0, str(SCRIPTS))
import Uniform2754WorkerThreeEarlyRates as R  # noqa: E402
import Uniform2754WorkerThreeEarlyWave as W  # noqa: E402
import Uniform2754WorkerThreeRetainedH12752 as H  # noqa: E402

CONFIGS = {
    16: (0, 23, 69, "SweepDonorCert16", "SweepDirected16"),
    32: (1, 27, 73, "SweepDonorCert32", "SweepDirected32"),
    64: (2, 28, 74, "SweepDonorCert64", "SweepDirected64"),
}


def fmt_nat(n: int) -> str:
    return "0" if n == 0 else (hex(n) if n >= 65536 else str(n))


def build_rd_index() -> dict[tuple[int, int], int]:
    rd_pairs = set()
    for k, (u, cnt) in enumerate([(16, 23), (32, 27), (64, 28)]):
        for idx in range(cnt):
            q = 46 + idx
            deg = 4 if q <= 51 else 3 if q <= 60 else 2
            for e in H.OLD:
                P, _, _, _ = R.prices(u, q, e)
                for t in range(36):
                    rd_pairs.add((max(P[t : t + 10]), deg))
    return {pair: i for i, pair in enumerate(sorted(rd_pairs))}


def emit_width(width: int, rd_idx: dict[tuple[int, int], int]) -> Path:
    k, count, cut, mod_name, dir_mod = CONFIGS[width]
    rows_out = []
    for idx in range(count):
        q = 46 + idx
        deg = 4 if q <= 51 else 3 if q <= 60 else 2
        cov = W.coverage(q)
        row_eps = []
        for e in H.OLD:
            P, _, g, rho = R.prices(width, q, e)
            rho88 = [-(-x >> 24) for x in rho]
            early = []
            for t in range(36):
                r = max(P[t : t + 10])
                c = cov[t]
                A, _ = R.selection(r, deg, c)
                M = R.moments(r)[deg]
                Y = r * (2048 ** (deg - 1)) * (c ** deg) if c > 0 else 0
                N = M + 5 * Y
                denom = (2048 * c) ** deg
                if c == 0 or N >= denom:
                    h_val = 0
                else:
                    _, maxima = R.ratios(r, deg)
                    h_val = 0
                    for kk, rat in enumerate(maxima, 1):
                        a = rat.numerator * (R.SHIFT * M) ** kk
                        b = rat.denominator * N
                        if h_val ** kk * b < a:
                            h_val = R.upper_root(a, b, kk)
                early.append((rd_idx[r, deg], h_val, list(A)))
            row_eps.append((q, deg, e, list(P), g, rho88, early))
        rows_out.append(row_eps)

    lines: list[str] = [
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
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 200000",
        "",
        "def allCerts : List (List TripleCertData) := [",
    ]
    for r_i, row_eps in enumerate(rows_out):
        lines.append("  [")
        for e_i, (q, deg, e, P, g, rho88, early) in enumerate(row_eps):
            p_s = "[" + ",".join(str(x) for x in P) + "]"
            rho_s = "[" + ",".join(fmt_nat(x) for x in rho88) + "]"
            er_s = "[" + ",".join(
                f"⟨{ri},{fmt_nat(hv)},[" + ",".join(fmt_nat(a) for a in Av) + "]⟩"
                for ri, hv, Av in early
            ) + "]"
            comma = "," if e_i + 1 < len(row_eps) else ""
            lines.append(f"    ⟨{k},{q},{deg},{e},{p_s},{g},{rho_s},{er_s}⟩{comma}")
        r_comma = "," if r_i + 1 < len(rows_out) else ""
        lines.append(f"  ]{r_comma}")
    lines.extend([
        "]",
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
    ])
    out = ROOT / "src" / f"Uniform2752{mod_name}.lean"
    out.write_text("\n".join(lines), encoding="utf-8")
    print(f"Wrote {out} ({out.stat().st_size} bytes)")
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--width", type=int, choices=(16, 32, 64), nargs="+", default=[16, 32, 64])
    args = ap.parse_args()
    rd_idx = build_rd_index()
    for w in args.width:
        emit_width(w, rd_idx)


if __name__ == "__main__":
    main()
