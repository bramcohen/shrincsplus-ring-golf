"""Generate src/Uniform2752SweepSelectionCert.lean (166 ratio tables + 624 selection/late certs)."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "docs" / "reduction" / "scripts"
sys.path.insert(0, str(SCRIPTS))
import Uniform2754WorkerThreeEarlyRates as R  # noqa: E402
import Uniform2754WorkerThreeEarlyWave as W  # noqa: E402
import Uniform2754WorkerThreeRetainedH12752 as H  # noqa: E402


def fmt_nat(n: int) -> str:
    return "0" if n == 0 else (hex(n) if n >= 65536 else str(n))


def main() -> None:
    rd_pairs = set()
    rows_624 = []
    for k, (u, cnt) in enumerate([(16, 23), (32, 27), (64, 28)]):
        for idx in range(cnt):
            q = 46 + idx
            deg = 4 if q <= 51 else 3 if q <= 60 else 2
            cov = W.coverage(q)
            for e in H.OLD:
                P, _, g, rho = R.prices(u, q, e)
                rho88 = [-(-x >> 24) for x in rho]
                early_roots = []
                for t in range(36):
                    r = max(P[t : t + 10])
                    rd_pairs.add((r, deg))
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
                    early_roots.append((r, c, h_val, list(A)))
                rows_624.append((k, q, deg, e, list(P), g, rho88, early_roots))

    rd_list = sorted(rd_pairs)
    rd_idx = {pair: i for i, pair in enumerate(rd_list)}

    lines: list[str] = [
        "import Uniform2752SweepSelection",
        "import Uniform2752SweepWaveBooks",
        "",
        "/-!",
        "# Certified ratio tables (166 `(r, d)` pairs) and selection/late-forest checks (624 triples)",
        "",
        "Regenerate with `python3 -IB generators/sweep_selection_cert_2752.py`.",
        "-/",
        "namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepSelectionCert",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepSelection",
        "open Short2755.Primary.RootGame.Alias29.Contacts.SweepWaveBooks",
        "open Short2755.Primary.RootGame.Alias29.Contacts.Wave",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 200000",
        "",
        "structure RatioData where",
        "  r : ℕ",
        "  d : ℕ",
        "  M : ℕ",
        "  one : List ℕ",
        "  rNum : List ℕ",
        "  rDen : List ℕ",
        "",
        "def ratioTable : Array RatioData := #[",
    ]
    for i, (r, deg) in enumerate(rd_list):
        one, maxima = R.ratios(r, deg)
        M = R.moments(r)[deg]
        one_s = "[" + ",".join(fmt_nat(x) for x in one) + "]"
        rn_s = "[" + ",".join(fmt_nat(x.numerator) for x in maxima) + "]"
        rd_s = "[" + ",".join(fmt_nat(x.denominator) for x in maxima) + "]"
        comma = "," if i + 1 < len(rd_list) else ""
        lines.append(f"  ⟨{r},{deg},{fmt_nat(M)},{one_s},{rn_s},{rd_s}⟩{comma}")
    lines.extend([
        "]",
        "",
        "theorem ratios_ok :",
        "    ratioTable.all (fun e => checkRatioEntry e.r e.d e.M e.one e.rNum e.rDen) = true := by",
        "  decide +kernel",
        "",
        "structure EarlyRootData where",
        "  rIdx : ℕ",
        "  h : ℕ",
        "  A : List ℕ",
        "",
        "structure TripleCertData where",
        "  k : ℕ",
        "  q : ℕ",
        "  d : ℕ",
        "  e : ℕ",
        "  P : List ℕ",
        "  g : ℕ",
        "  rho88 : List ℕ",
        "  early : List EarlyRootData",
        "",
        "def checkTripleSelection (tr : TripleCertData) : Bool :=",
        "  let bd := bookOf tr.q",
        "  let cov := coverage tr.q bd.z bd.u bd.d",
        "  let okEarly := (List.range 36).all fun t =>",
        "    let er := tr.early.getD t ⟨0, 0, []⟩",
        "    let rd := ratioTable.getD er.rIdx ⟨0, 2, 0, [], [], []⟩",
        "    let rMax := (List.range 10).foldl (fun m j => max m (tr.P.getD (t + j) 0)) 0",
        "    decide (rd.r = rMax) && decide (rd.d = tr.d) &&",
        "      checkRootSelection rd.r rd.d (cov.getD t 0) er.h (tr.rho88.getD t 0)",
        "        er.A rd.M rd.one rd.rNum rd.rDen",
        "  let okLate := (List.range 8).all fun i =>",
        "    let t := 36 + i",
        "    let rMax := (List.range (44 - t)).foldl (fun m j => max m (tr.P.getD (t + 2 + j) 0)) 0",
        "    checkLateRoot t (tr.P.getD t 0) (tr.P.getD (t + 1) 0) rMax (tr.rho88.getD t 0)",
        "  okEarly && okLate",
        "",
        "#print axioms ratios_ok",
        "end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepSelectionCert",
        "",
    ])
    out = ROOT / "src" / "Uniform2752SweepSelectionCert.lean"
    out.write_text("\n".join(lines), encoding="utf-8")
    print(f"Wrote {out} ({out.stat().st_size} bytes), {len(rd_list)} ratio entries")


if __name__ == "__main__":
    main()
