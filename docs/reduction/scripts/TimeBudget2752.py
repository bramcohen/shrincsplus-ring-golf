"""Source-inventory and phase-ledger verification for TimeBudget2752.md.

Verifies:
1. Every measured src/ file and byte count cited across C1 (Part 0, C1a, C1b, C1c, C1e),
   C3 (Alias29Check*), and C6 (Uniform2754PairedHigh*) directly on src/;
2. Exact column-by-column additivity of the 8-family Baseline B table (§2.4), the 7-cut
   non-overlapping cut list C1-C7 (§3), the phase summary (§2.3: Baseline B - Sum(C1..C7) ==
   Post-cut in Build, Export, Replay, Total, and Margin to 36,000 s), even midpoint parity
   and row-by-row exactness of the central Running Balance table (§3), and the flagged
   sequential-replay sensitivity table (§2.5);
3. Presence of the verified summary ranges in docs/reduction/TimeBudget2752.md.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]

CHOSEN_33 = tuple(
    sorted([(q, 16) for q in range(9, 28)] + [(q, 32) for q in range(12, 26)])
)
UNCHOSEN_7 = ((6, 16), (7, 16), (8, 16), (9, 32), (10, 32), (11, 32), (26, 32))

# §2.4 non-overlapping 8-family decomposition of Baseline B (KTC active, 33-cell + LC union)
# (id, B_lo, B_hi, X_lo, X_hi, R_lo, R_hi)
FAMILIES = (
    ("F1_Product33",     3300, 5700, 600, 1200, 51600, 74000),
    ("F2_LegacyLoadLC",   900, 1300, 100,  200, 18000, 24000),
    ("F3_Alias29Check",   550,  850,  90,  150,  9200, 13400),
    ("F4_LateD1",         400,  700,  90,  190,  5900,  9100),
    ("F5_HeavyRetained", 1700, 2900, 360,  700,  5600,  9200),
    ("F6_PairedRimInt",  1250, 2250, 280,  520,  6400, 10600),
    ("F7_TacticAssembly",2900, 4300,  80,  140,  1500,  2500),
    ("F8_HelperLaunch",  5400, 8200,   0,    0,     0,     0),
)

# §3 mutually disjoint cuts C1..C7 against Baseline B
# (id, mapped_family_idx, dB_lo, dB_hi, dX_lo, dX_hi, dR_lo, dR_hi, bytes_lo, bytes_hi)
CUTS = (
    ("C1", 0, 2200, 3800, 500, 900, 46800, 65600, 6210000,  6655000),
    ("C2", 1,  900, 1300, 100, 200, 18000, 24000,  634000,   887000),
    ("C3", 2,  400,  560,  50,  90,  8600, 11800,  480000,   544000),
    ("C4", 3,  150,  290,  50, 110,  4800,  7400, 1500000,  2670000),
    ("C5", 4, 1200, 2160, 300, 540,  4000,  6800, 2500000, 14000000),
    ("C6", 5,  700, 1340, 200, 360,  4800,  8200, 1555000,  4535000),
    ("C7", 7, 3100, 4900,   0,   0,     0,     0,  350000,   530000),
)


def verify_src_inventory(src: Path) -> dict[str, int]:
    unchosen = []
    for q, u in UNCHOSEN_7:
        unchosen.extend(sorted(src.glob(f"Uniform2752FinalPProductCell{q}_{u}*.lean")))
    for q in (7, 8):
        unchosen.extend(sorted(src.glob(f"Uniform2752FinalPProductGBankQ{q}*.lean")))
    unchosen.extend(sorted(src.glob("Uniform2752FinalPProductRootCostV4*.lean")))
    part0_bytes = sum(p.stat().st_size for p in unchosen)
    assert len(unchosen) == 98 and part0_bytes == 1560719

    c1a_files = []
    c1b_files = []
    c1c_files = []
    raw_rad_bytes = 0
    for q, u in CHOSEN_33:
        tag = f"{q}_{u}"
        text = (src / f"Uniform2752FinalPProductCell{tag}Defs.lean").read_text()
        marker = f"def rawRad{tag} "
        span = text.split(marker, 1)[1].split(f"def radLeaf{tag} ", 1)[0]
        raw_rad_bytes += len((marker + span).encode())
        c1c_files.append(src / f"Uniform2752FinalPProductCell{tag}StepG.lean")
        if u == 32:
            for suf in ("StepC", "StepD1", "StepD", "StepE1", "StepE", "StepF1", "StepF"):
                c1a_files.append(src / f"Uniform2752FinalPProductCell{tag}{suf}.lean")
        for suf in ("StepB1b", "StepB2a", "StepB2"):
            c1b_files.append(src / f"Uniform2752FinalPProductCell{tag}{suf}.lean")

    c1a_bytes = sum(p.stat().st_size for p in c1a_files)
    c1b_bytes = sum(p.stat().st_size for p in c1b_files)
    c1c_bytes = sum(p.stat().st_size for p in c1c_files)
    scalar_files = sorted(src.glob("Uniform2752FinalPProductScalarCells*.lean"))
    scalar_bytes = sum(p.stat().st_size for p in scalar_files)
    assert len(c1a_files) == 98 and c1a_bytes == 870954
    assert len(c1b_files) == 99 and c1b_bytes == 782573
    assert len(c1c_files) == 33 and c1c_bytes == 1089965
    assert raw_rad_bytes == 2568924 and scalar_bytes == 1380559

    check_files = sorted(src.glob("Alias29Check*.lean"))
    check_bytes = sum(p.stat().st_size for p in check_files)
    assert len(check_files) == 220 and check_bytes == 880082

    ph_files = sorted(src.glob("Uniform2754PairedHigh*.lean"))
    ph_bytes = sum(p.stat().st_size for p in ph_files)
    assert len(ph_files) == 319 and ph_bytes == 366042

    return {
        "part0_bytes": part0_bytes,
        "c1a_bytes": c1a_bytes,
        "c1b_bytes": c1b_bytes,
        "c1c_bytes": c1c_bytes,
        "c1e_lit_bytes": raw_rad_bytes + scalar_bytes,
        "check_bytes": check_bytes,
        "pairedhigh_bytes": ph_bytes,
    }


def main() -> None:
    inv = verify_src_inventory(ROOT / "src")
    note_text = (ROOT / "docs/reduction/TimeBudget2752.md").read_text()

    for fam in FAMILIES:
        for idx in (1, 3, 5):
            assert fam[idx] <= fam[idx + 1] and (fam[idx] + fam[idx + 1]) % 2 == 0
    for cut in CUTS:
        for idx in (2, 4, 6):
            assert cut[idx] <= cut[idx + 1] and (cut[idx] + cut[idx + 1]) % 2 == 0

    b_pre = (sum(x[1] for x in FAMILIES), sum(x[2] for x in FAMILIES))
    x_pre = (sum(x[3] for x in FAMILIES), sum(x[4] for x in FAMILIES))
    r_pre = (sum(x[5] for x in FAMILIES), sum(x[6] for x in FAMILIES))
    t_pre = (b_pre[0] + x_pre[0] + r_pre[0], b_pre[1] + x_pre[1] + r_pre[1])

    db = (sum(x[2] for x in CUTS), sum(x[3] for x in CUTS))
    dx = (sum(x[4] for x in CUTS), sum(x[5] for x in CUTS))
    dr = (sum(x[6] for x in CUTS), sum(x[7] for x in CUTS))
    dt = (db[0] + dx[0] + dr[0], db[1] + dx[1] + dr[1])
    dbytes = (sum(x[8] for x in CUTS), sum(x[9] for x in CUTS))

    b_post = (b_pre[0] - db[0], b_pre[1] - db[1])
    x_post = (x_pre[0] - dx[0], x_pre[1] - dx[1])
    r_post = (r_pre[0] - dr[0], r_pre[1] - dr[1])
    t_post = (b_post[0] + x_post[0] + r_post[0], b_post[1] + x_post[1] + r_post[1])
    margin = (36000 - t_post[1], 36000 - t_post[0])

    # Per-family non-negative monotonic residuals
    cut_by_fam = {c[1]: c for c in CUTS}
    for i, fam in enumerate(FAMILIES):
        c = cut_by_fam.get(i)
        cb_lo, cb_hi = (c[2], c[3]) if c else (0, 0)
        cx_lo, cx_hi = (c[4], c[5]) if c else (0, 0)
        cr_lo, cr_hi = (c[6], c[7]) if c else (0, 0)
        assert 0 <= fam[1] - cb_lo <= fam[2] - cb_hi
        assert 0 <= fam[3] - cx_lo <= fam[4] - cx_hi
        assert 0 <= fam[5] - cr_lo <= fam[6] - cr_hi

    # Exact central running balance check
    cb, cx, cr = (b_pre[0] + b_pre[1]) // 2, (x_pre[0] + x_pre[1]) // 2, (r_pre[0] + r_pre[1]) // 2
    assert (cb, cx, cr, cb + cx + cr) == (21300, 2350, 120500, 144150)
    for c in CUTS:
        cb -= (c[2] + c[3]) // 2
        cx -= (c[4] + c[5]) // 2
        cr -= (c[6] + c[7]) // 2
    assert (cb, cx, cr, cb + cx + cr) == (9800, 650, 15100, 25550)

    # Sensitivity scenarios S0 (1.0x), S1 (1.5x), S2 (2.0x) on residual kernel K_res
    r_elab = (FAMILIES[6][5], FAMILIES[6][6])  # (1500, 2500)
    k_res = (r_post[0] - r_elab[0], r_post[1] - r_elab[1])  # (9700, 16500)
    bx_post = (b_post[0] + x_post[0], b_post[1] + x_post[1])  # (8150, 12750)
    s1_tot = (bx_post[0] + r_elab[0] + (3 * k_res[0]) // 2, bx_post[1] + r_elab[1] + (3 * k_res[1]) // 2)
    s2_tot = (bx_post[0] + r_elab[0] + 2 * k_res[0], bx_post[1] + r_elab[1] + 2 * k_res[1])
    assert s1_tot == (24200, 40000) and s2_tot == (29050, 48250)

    # Ensure key numbers match TimeBudget2752.md prose/tables
    for token in (
        "116,200–172,100",
        "96,850–140,350",
        "19,350–31,750",
        "25,550",
        "10,450",
        "49,500–70,300",
        "19,000–25,500",
        "9,050–12,450",
        "5,700–9,900",
        "24,200–40,000",
        "29,050–48,250",
    ):
        assert token in note_text, f"Missing token in TimeBudget2752.md: {token}"

    lines = [
        f"measured_src_bytes: part0={inv['part0_bytes']} c1a={inv['c1a_bytes']} c1b={inv['c1b_bytes']} c1c={inv['c1c_bytes']} c1e_lit={inv['c1e_lit_bytes']} check={inv['check_bytes']} pairedhigh={inv['pairedhigh_bytes']}",
        f"baseline_b_ktc: B={b_pre[0]}..{b_pre[1]} X={x_pre[0]}..{x_pre[1]} R={r_pre[0]}..{r_pre[1]} total={t_pre[0]}..{t_pre[1]}",
        f"cuts_c1_to_c7: dB={db[0]}..{db[1]} dX={dx[0]}..{dx[1]} dR={dr[0]}..{dr[1]} dTotal={dt[0]}..{dt[1]} dBytes=-{dbytes[0]}..-{dbytes[1]}",
        f"post_cut_and_sensitivity: B={b_post[0]}..{b_post[1]} X={x_post[0]}..{x_post[1]} R={r_post[0]}..{r_post[1]} total={t_post[0]}..{t_post[1]} margin=+{margin[0]}..+{margin[1]} s1_1p5x={s1_tot[0]}..{s1_tot[1]} s2_2p0x={s2_tot[0]}..{s2_tot[1]}",
    ]
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
