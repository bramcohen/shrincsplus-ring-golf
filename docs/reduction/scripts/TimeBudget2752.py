"""Source-inventory, Elab.async audit, and 9-family phase-ledger verification for TimeBudget2752.md (v3).

Verifies:
1. Every measured src/ file count, byte count, and `set_option Elab.async false` count cited
   across C1 (Part 0, C1a, C1b, C1c, C1e, 529/529 sync kernel files), C2 (0/428 Load*),
   C3 (220 Alias29Check* files = 880,082 B, 0/110 *B..F sync), C4 (133/133 LateProductRows* &
   112/257 LateDirect* sync), C5 (1/144 Retain*, 51/115 InteriorBandSieve*), and C6 (319
   PairedHigh* = 366,042 B, 0/319 sync; 0/158 Rim* sync);
2. Exact column-by-column additivity of the 9-family Baseline B table (§2.4, including explicit
   Row 8 Unwritten Lean), the 7-cut disjoint cut list C1-C7 (§3), the phase summary (§2.3:
   Baseline B - Sum(C1..C7) == Post-cut in Build, Export, Replay, Total, and Margin to the
   34,500 s slow-runner gate), even midpoint parity and row-by-row exactness of the central
   Running Balance table (§3), and the three §2.5 replay-sensitivity scenarios (S0, S1, S2);
3. Absence of discarded outlier figures (7.16x / 290 s) and presence of all v3 figures in
   docs/reduction/TimeBudget2752.md.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
SLOW_RUNNER_GATE = 34500
HARD_CGROUP_CAP = 36000

CHOSEN_33 = tuple(
    sorted([(q, 16) for q in range(9, 28)] + [(q, 32) for q in range(12, 26)])
)
UNCHOSEN_7 = ((6, 16), (7, 16), (8, 16), (9, 32), (10, 32), (11, 32), (26, 32))

# §2.4 non-overlapping 9-family decomposition of Baseline B (KTC active, 33-cell + LC + Unwritten Lean)
# (id, B_lo, B_hi, X_lo, X_hi, R_lo, R_hi)
FAMILIES = (
    ("F1_FinalPProduct33",    3300, 5700, 600, 1200, 61000, 94000),
    ("F2_LegacyLoadLC",        900, 1300, 100,  200, 18000, 28000),
    ("F3_Alias29Check",        550,  850,  90,  150,  9200, 13600),
    ("F4_LateIncomplete",      400,  700,  90,  190,  5900,  9100),
    ("F5_HeavyRetainedWalk",  1700, 2900, 360,  700,  5600,  9400),
    ("F6_PairedRimInterior",  1250, 2250, 280,  520,  6400, 10600),
    ("F7_WrittenTactic",      2500, 3700,  70,  130,  1300,  2100),
    ("F8_UnwrittenLean",       900, 2100,  50,  150,   700,  1900),
    ("F9_HelperLaunch",       5400, 8200,   0,    0,     0,     0),
)

# §3 mutually disjoint cuts C1..C7 against Baseline B
# (id, mapped_family_idx, dB_lo, dB_hi, dX_lo, dX_hi, dR_lo, dR_hi, bytes_lo, bytes_hi)
CUTS = (
    ("C1", 0, 2200, 3800, 500, 900, 54000, 83000, 6210000,  6655000),
    ("C2", 1,  900, 1300, 100, 200, 18000, 28000,  634000,   887000),
    ("C3", 2,  400,  560,  50,  90,  8600, 11800,  480000,   544000),
    ("C4", 3,  150,  290,  50, 110,  4800,  7400, 1500000,  2670000),
    ("C5", 4, 1200, 2160, 300, 540,  4000,  7000, 2500000, 14000000),
    ("C6", 5,  700, 1340, 200, 360,  4800,  8200, 1555000,  4535000),
    ("C7", 8, 3100, 4900,   0,   0,     0,     0,  350000,   530000),
)


def count_sync(files: list[Path]) -> tuple[int, int]:
    return sum(1 for p in files if "Elab.async false" in p.read_text(errors="ignore")), len(files)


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

    # Verify Elab.async false inventory across families
    prod_steps = sorted(src.glob("Uniform2752FinalPProductCell*Step*.lean"))
    assert count_sync(prod_steps) == (524, 524)
    assert count_sync(scalar_files) == (5, 5)
    assert count_sync(sorted(src.glob("Uniform2754Load*.lean"))) == (0, 428)
    assert count_sync(sorted(src.glob("Alias29Check*[BCDEF].lean"))) == (0, 110)
    assert count_sync(sorted(src.glob("Uniform2754LateProductRows*.lean"))) == (133, 133)
    assert count_sync(sorted(src.glob("LateDirect*.lean"))) == (112, 257)
    assert count_sync(ph_files) == (0, 319)
    assert count_sync(sorted(src.glob("Uniform2754Rim*.lean"))) == (0, 158)
    assert count_sync(sorted(src.glob("Retain*.lean"))) == (1, 144)
    assert count_sync(sorted(src.glob("Uniform2752InteriorBandSieve*.lean"))) == (51, 115)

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

    # Ensure discarded outlier figures do not appear anywhere in the note
    assert "7.16" not in note_text, "Discarded 7.16x ratio still present"
    assert "290 s" not in note_text, "Discarded 290 s figure still present"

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
    margin_34500 = (SLOW_RUNNER_GATE - t_post[1], SLOW_RUNNER_GATE - t_post[0])
    margin_36000 = (HARD_CGROUP_CAP - t_post[1], HARD_CGROUP_CAP - t_post[0])
    assert margin_34500 == (-3190, 11910) and margin_36000 == (-1690, 13410)

    # Per-family non-negative monotonic residuals
    cut_by_fam = {c[1]: c for c in CUTS}
    residuals = {}
    for i, fam in enumerate(FAMILIES):
        c = cut_by_fam.get(i)
        cb_lo, cb_hi = (c[2], c[3]) if c else (0, 0)
        cx_lo, cx_hi = (c[4], c[5]) if c else (0, 0)
        cr_lo, cr_hi = (c[6], c[7]) if c else (0, 0)
        assert 0 <= fam[1] - cb_lo <= fam[2] - cb_hi
        assert 0 <= fam[3] - cx_lo <= fam[4] - cx_hi
        assert 0 <= fam[5] - cr_lo <= fam[6] - cr_hi
        residuals[fam[0]] = (fam[5] - cr_lo, fam[6] - cr_hi)

    # Exact central running balance check against 34,500 s slow-runner gate
    cb, cx, cr = (b_pre[0] + b_pre[1]) // 2, (x_pre[0] + x_pre[1]) // 2, (r_pre[0] + r_pre[1]) // 2
    assert (cb, cx, cr, cb + cx + cr) == (22300, 2440, 138400, 163140)
    expected_steps = (
        (19300, 1740, 69900, 90940, -56440),
        (18200, 1590, 46900, 66690, -32190),
        (17720, 1520, 36700, 55940, -21440),
        (17500, 1440, 30600, 49540, -15040),
        (15820, 1020, 25100, 41940, -7440),
        (14800,  740, 18600, 34140,   360),
        (10800,  740, 18600, 30140,  4360),
    )
    for c, exp in zip(CUTS, expected_steps):
        cb -= (c[2] + c[3]) // 2
        cx -= (c[4] + c[5]) // 2
        cr -= (c[6] + c[7]) // 2
        tot = cb + cx + cr
        assert (cb, cx, cr, tot, SLOW_RUNNER_GATE - tot) == exp

    # §2.5 sensitivity scenarios S1 (2.0x on async-logged kernel residuals) and S2 (1.25x on all kernel residuals)
    async_k_res = (
        residuals["F3_Alias29Check"][0] + residuals["F5_HeavyRetainedWalk"][0] + residuals["F6_PairedRimInterior"][0],
        residuals["F3_Alias29Check"][1] + residuals["F5_HeavyRetainedWalk"][1] + residuals["F6_PairedRimInterior"][1],
    )
    sync_k_res = (
        residuals["F1_FinalPProduct33"][0] + residuals["F4_LateIncomplete"][0],
        residuals["F1_FinalPProduct33"][1] + residuals["F4_LateIncomplete"][1],
    )
    all_k_res = (async_k_res[0] + sync_k_res[0], async_k_res[1] + sync_k_res[1])
    assert async_k_res == (3800, 6600) and sync_k_res == (8100, 12700) and all_k_res == (11900, 19300)

    s1_tot = (t_post[0] + async_k_res[0], t_post[1] + async_k_res[1])
    s2_tot = (t_post[0] + all_k_res[0] // 4, t_post[1] + all_k_res[1] // 4)
    assert s1_tot == (26390, 44290) and s2_tot == (25565, 42515)

    for token in (
        "34,500",
        "2,233 s",
        "1,020.65 s",
        "2,076 s",
        "268 s",
        "259 s",
        "1,358 s",
        "1.18",
        "64,453",
        "126,640–199,640",
        "104,050–161,950",
        "22,590–37,690",
        "30,140",
        "+4,360",
        "56,700–87,700",
        "9,050–12,450",
        "1,650–4,150",
        "26,390–44,290",
        "25,565–42,515",
    ):
        assert token in note_text, f"Missing token in TimeBudget2752.md: {token}"

    lines = [
        f"measured_src_and_sync: part0={inv['part0_bytes']} c1a={inv['c1a_bytes']} c1b={inv['c1b_bytes']} c1c={inv['c1c_bytes']} c1e_lit={inv['c1e_lit_bytes']} check={inv['check_bytes']} pairedhigh={inv['pairedhigh_bytes']} prod_sync=529/529 check_bf_sync=0/110",
        f"baseline_b_9fam_ktc: B={b_pre[0]}..{b_pre[1]} X={x_pre[0]}..{x_pre[1]} R={r_pre[0]}..{r_pre[1]} total={t_pre[0]}..{t_pre[1]} unwritten_lean=1650..4150",
        f"cuts_c1_to_c7: dB={db[0]}..{db[1]} dX={dx[0]}..{dx[1]} dR={dr[0]}..{dr[1]} dTotal={dt[0]}..{dt[1]} dBytes=-{dbytes[0]}..-{dbytes[1]}",
        f"post_cut_gate34500: B={b_post[0]}..{b_post[1]} X={x_post[0]}..{x_post[1]} R={r_post[0]}..{r_post[1]} total={t_post[0]}..{t_post[1]} margin34500={margin_34500[0]}..+{margin_34500[1]} s1_async2x={s1_tot[0]}..{s1_tot[1]} s2_k1p25x={s2_tot[0]}..{s2_tot[1]}",
    ]
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
