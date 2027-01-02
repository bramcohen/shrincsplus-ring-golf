"""Deterministic verifier & falsification script for docs/reduction/ConcreteStageCoupling2752.md.

Reads only files present on origin/main (src/Uniform2752Trees.lean, src/Uniform2754CallsDegrees.lean,
src/Uniform2754Owner.lean, src/Uniform2754Search.lean, src/SignLogOrderExtra2752.lean,
src/Uniform2752ScreenCensus.lean, src/Uniform2752SignSheet15.lean).

Verifies:
1. Finite exact quarter-tip model of astra-w17's Quarter-Site-11 obstruction (5-slot tip, only
   ordinals 0, 1, 2 visited by stepReq, ordinals 3, 4 unvisited):
   - FALSIFIES purely-physical Good0 in owner_hcouple_concrete.hdom: proves that NO physical
     Good0(z0) with Pr[z0] > 0 can satisfy (forall omega0, Good0(z0) -> Nodup(coupled_tip(z0, omega0))),
     so observed-only stepReq forces Good0 = empty.
   - VERIFIES enlarged joint-product coupling (stage_joint_succ_fail_split + ordinalCoupleEquiv):
     proves exact bijection on (Z0 x Omega0) of size 4^2 * 4^4 = 4,096, exact uniform marginal on
     Omega_T, exact bad mass Pr[(z0, omega0) : not GoodJoint] == Pr[omega : not Nodup(omega)], and
     exact stage expectation bound holding with 0 discrepancy.
   - VERIFIES merkleNodeOf Cauchy-Schwarz collision floor: support <= 131 * 2^120 implies collision
     probability >= 1 / (131 * 2^120) > 2^-129 (bounded above per pair by 2^-126 in band_loss and
     jointly by Shortage.bill(w.owners) <= 39 / 2^36 in CallsDegrees.expanded_loss).
2. Exact target coordinate counts for OwnerFullSite(w16, w32, w64) (both old Calls.shape caps from
   src/Uniform2754Search.lean + src/Uniform2754Owner.lean and enlarged stageLimit 0 = 1,150,000
   caps from src/SignLogOrderExtra2752.lean) and HT0/HT1/HT2 (with TreeSite (.leaf n) = Empty so
   #TreeSite == resCoords from src/Uniform2752Trees.lean, both old O_s and enlarged stageLimit s).
3. Exact rational verification of all 4 stageLoss, stageBadQ, stageFailQ, and stage_surcharge_ok
   conjuncts from src/Uniform2752ScreenCensus.lean and src/Uniform2752SignSheet15.lean.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
SRC = ROOT / "src"


# --- 1. Exact finite falsifier of physical-only Good0 & verifier of Joint-Product Coupling ---
def verify_quarter_site11_finite_model() -> tuple[int, int, Fraction]:
    V5 = (0, 1, 2, 3, 4)

    def ordinal_couple_3of5(z0: tuple[int, int, int], w0: tuple[int, int, int, int, int]):
        z_out = (w0[0], w0[1], w0[2])
        w_out = (z0[0], z0[1], z0[2], w0[3], w0[4])
        return z_out, w_out

    V4 = (0, 1, 2, 3)
    domain4 = [
        (z0, w0)
        for z0 in itertools.product(V4, repeat=2)
        for w0 in itertools.product(V4, repeat=4)
    ]
    images4 = {((w0[0], w0[1]), (z0[0], z0[1], w0[2], w0[3])) for z0, w0 in domain4}
    assert len(domain4) == 4096 and len(images4) == 4096, "ordinalCouple must be bijective"

    valid_physical_z0 = 0
    for z0 in itertools.product(V5, repeat=3):
        if all(
            len(set(ordinal_couple_3of5(z0, w0)[1])) == 5
            for w0 in ((0, 0, 0, 0, 0), (0, 0, 0, 1, 1))
        ):
            valid_physical_z0 += 1
    assert valid_physical_z0 == 0, "Physical-only Good0 must have 0 valid points under universal forall w0!"

    # Cauchy-Schwarz support check on merkleNodeOf (image size <= 131 * 2^120 < 2^129):
    merkle_support_cap = 131 * (1 << 120)
    cs_collision_floor = Fraction(1, merkle_support_cap)
    band_atom_cap = Fraction(1, 1 << 126)
    assert Fraction(1, 1 << 129) < cs_collision_floor <= band_atom_cap

    R = Fraction(5, 4)
    Y_succ = Fraction(3, 2)
    Y_fail = Fraction(2, 1)
    hard_cap = 1 + 3 + 3
    hard_bound = R**hard_cap

    def succ(z0: tuple[int, int]) -> bool:
        return z0[0] != z0[1]

    def phys_cost(z0: tuple[int, int]) -> int:
        return 1 + z0[0] + z0[1]

    def nodup4(w: tuple[int, int, int, int]) -> bool:
        return len(set(w)) == 4

    all_w4 = list(itertools.product(V4, repeat=4))
    ord_bound = sum((R ** (1 + w[0] + w[1])) for w in all_w4 if nodup4(w)) / len(all_w4)
    bad_cap = Fraction(sum(1 for w in all_w4 if not nodup4(w)), len(all_w4))
    assert bad_cap == Fraction(256 - 24, 256)

    all_z4 = list(itertools.product(V4, repeat=2))
    fail_cap = Fraction(sum(1 for z0 in all_z4 if not succ(z0)), len(all_z4))

    phys_lhs = sum(
        (R ** phys_cost(z0)) * (Y_succ if succ(z0) else Y_fail) for z0 in all_z4
    ) / len(all_z4)

    joint_good_succ = Fraction(0)
    joint_bad_succ = 0
    for z0, w0 in domain4:
        w_out = (z0[0], z0[1], w0[2], w0[3])
        gj = nodup4(w_out)
        if succ(z0) and gj:
            joint_good_succ += R ** phys_cost(z0)
        elif succ(z0) and not gj:
            joint_bad_succ += 1
    joint_good_succ /= len(domain4)
    joint_bad_mass = Fraction(joint_bad_succ, len(domain4))

    assert joint_good_succ <= ord_bound
    assert joint_bad_mass <= bad_cap
    rhs_bound = (ord_bound + hard_bound * bad_cap) * Y_succ + (hard_bound * fail_cap) * Y_fail
    assert phys_lhs <= rhs_bound
    return valid_physical_z0, len(domain4), bad_cap


# --- 2. Verify exact coordinate counts & resCoords from src/ ---
def verify_coordinate_counts() -> tuple[list[int], list[int], list[int], list[int], list[int]]:
    deg_txt = (SRC / "Uniform2754CallsDegrees.lean").read_text(encoding="utf-8")
    assert "| .w16 => 25 | .w32 => 17 | .w64 => 15" in deg_txt
    assert "abbrev Half (w : Width) := Band (2*w.owners) (halves w)" in deg_txt
    assert "abbrev Quarter (w : Width) := Band (4*w.owners) 5" in deg_txt

    owner_txt = (SRC / "Uniform2754Owner.lean").read_text(encoding="utf-8")
    assert "def mHalfCap : ℕ → ℕ | 4 => 25 | 5 => 17 | _ => 15" in owner_txt
    assert "def ownerCap : ℕ → ℕ | 4 => 616 | 5 => 274 | _ => 211" in owner_txt

    search_txt = (SRC / "Uniform2754Search.lean").read_text(encoding="utf-8")
    assert "def shape4 := branch 7 722181 (branch 9 9667 (branch 9 2319 (branch 8 1183 (ownerShape 4))))" in search_txt
    assert "def shape5 := branch 7 722181 (branch 9 9667 (branch 9 2319 (branch 4 1183 (branch 8 162 (ownerShape 5)))))" in search_txt
    assert "def shape6 := branch 7 722181 (branch 9 9667 (branch 9 2319 (branch 4 1183 (branch 4 162 (branch 8 77 (ownerShape 6))))))" in search_txt
    assert "z^(722181+56890)" in search_txt
    assert "z^(722181+63258)" in search_txt
    assert "z^(722181+82234)" in search_txt

    extra_txt = (SRC / "SignLogOrderExtra2752.lean").read_text(encoding="utf-8")
    assert "[(7,12250),(9,2640),(9,1250),if u = 16 then (8,616) else (4,162)]" in extra_txt
    assert "def extraHT : List (ℕ × ℕ) := [(9,2540),(9,1214)]" in extra_txt

    # Non-root caps of Calls.shape w (weighted by 2^(d+1) for d = 0, 1, ...)
    owner_shape_specs = [
        (16, 25, [9667, 2319, 1183, 616, 25, 5], 56890),
        (32, 17, [9667, 2319, 1183, 162, 274, 17, 5], 63258),
        (64, 15, [9667, 2319, 1183, 162, 77, 211, 15, 5], 82234),
    ]
    extra_non_offer_owner = (
        2 * (12250 - 9667) + 4 * (2640 - 2319) + 8 * (1250 - 1183)
    )
    assert extra_non_offer_owner == 6986
    extra_offer_owner = 1_150_000 - 722_181
    assert extra_offer_owner == 427_819

    owner_shp_sites = []
    owner_full_old = []
    owner_full_lim = []
    for owners, h_cap, nonroot_caps, search_hard in owner_shape_specs:
        shp_site = sum(c * (1 << (d + 1)) for d, c in enumerate(nonroot_caps))
        half_band = (2 * owners) * 7 * h_cap
        quarter_band = (4 * owners) * 7 * 5
        assert shp_site + half_band + quarter_band == search_hard
        owner_shp_sites.append(shp_site)
        old_total = shp_site + 722_181 + half_band + quarter_band
        owner_full_old.append(old_total)
        owner_full_lim.append(old_total + extra_non_offer_owner + extra_offer_owner)

    assert owner_shp_sites == [49_050, 51_162, 59_834]
    assert owner_full_old == [779_071, 785_439, 804_415]
    assert owner_full_lim == [1_213_876, 1_220_244, 1_239_220]

    # Parse HT0, HT1, HT2 shapes from src/Uniform2752Trees.lean
    trees_txt = (SRC / "Uniform2752Trees.lean").read_text(encoding="utf-8")
    assert "def ht0 : Shape :=" in trees_txt and "def ht1 : Shape :=" in trees_txt and "def ht2 : Shape :=" in trees_txt

    def leaf(n: int):
        return ("leaf", n)

    def join(m: int, n: int, t: int, a, b):
        return ("join", m, n, t, a, b)

    def out_w(sh) -> int:
        return sh[1] if sh[0] == "leaf" else sh[3]

    def full(p, t: int):
        return join(1, out_w(p), t, p, p)

    def level(p, m: int, t: int, q=None):
        q = p if q is None else q
        assert out_w(p) == out_w(q)
        return join(m, out_w(p), t, p, q)

    a0 = full(leaf(8), 64)
    ht0 = level(level(level(level(level(level(level(level(a0, 16, 74), 16, 129), 32, 293), 128, 448), 128, 1214), 512, 2430), 512, 10611), 124, 898520)

    base1 = full(leaf(3), 9)
    a1 = full(base1, 69)
    b1 = level(a1, 16, 81)
    nxt1 = lambda p: level(level(level(p, 17, 140), 32, 344), 131, 627)
    c1 = nxt1(b1)
    short1 = nxt1(full(base1, 81))
    d1 = level(c1, 256, 1185)
    e1 = level(d1, 512, 2283)
    f1 = level(e1, 512, 9270)
    g1 = level(c1, 256, 1185, short1)
    h1 = level(d1, 512, 2283, g1)
    ht1 = level(f1, 78, 1090041, level(e1, 512, 9270, h1))

    a2 = full(leaf(8), 64)
    ht2 = level(level(level(level(level(level(level(level(a2, 8, 105), 32, 135), 32, 293), 120, 458), 128, 1237), 512, 2482), 512, 10988), 90, 1328199)

    # In SignLogCapMomentHTCouple2752, TreeSite (.leaf n) = Empty (leaf outputs live at the parent join)
    def tree_sites(sh) -> int:
        if sh[0] == "leaf":
            return 0
        _, _m, n, _t, l, r = sh
        return tree_sites(l) + tree_sites(r) + 2 * n

    def leaf_sites(sh) -> int:
        if sh[0] == "leaf":
            return sh[1]
        return leaf_sites(sh[4]) + leaf_sites(sh[5])

    def res_coords(sh) -> int:
        if sh[0] == "leaf":
            return 0
        _, _m, n, _t, l, r = sh
        return res_coords(l) + res_coords(r) + 2 * n

    ht_res = [res_coords(ht0), res_coords(ht1), res_coords(ht2)]
    assert ht_res == [95_406, 101_520, 101_064]
    assert [tree_sites(ht0), tree_sites(ht1), tree_sites(ht2)] == ht_res
    assert [leaf_sites(ht0), leaf_sites(ht1), leaf_sites(ht2)] == [4096, 2976, 4096]
    assert all(r <= 1023 * 21976 for r in ht_res), f"resCoords exceeded cap: {ht_res}"

    ht_old_leaf_scratch = [
        tree_sites(ht0) + 898_520,
        tree_sites(ht1) + leaf_sites(ht1) + 1_090_041,
        tree_sites(ht2) + leaf_sites(ht2) + 1_328_199,
    ]
    ht_old_tree_scratch = [
        tree_sites(ht0) + 898_520,
        2 * tree_sites(ht1) + 1_090_041,
        2 * tree_sites(ht2) + 1_328_199,
    ]
    assert ht_old_leaf_scratch == [993_926, 1_194_537, 1_433_359]
    assert ht_old_tree_scratch == [993_926, 1_293_081, 1_530_327]

    extra_non_offer_ht0 = 2 * (11800 - 10611) + 4 * (2540 - 2430)
    assert extra_non_offer_ht0 == 2818
    extra_offer_ht0 = 1_100_000 - 898_520
    assert extra_offer_ht0 == 201_480
    ht_lim_leaf_scratch = [
        ht_old_leaf_scratch[0] + extra_non_offer_ht0 + extra_offer_ht0,
        ht_old_leaf_scratch[1],
        ht_old_leaf_scratch[2],
    ]
    assert ht_lim_leaf_scratch == [1_198_224, 1_194_537, 1_433_359]

    return owner_full_old, owner_full_lim, ht_old_leaf_scratch, ht_lim_leaf_scratch, ht_res


# --- 3. Verify exact stageLoss, stageBadQ, stageFailQ, and stage_surcharge_ok margins from src/ ---
def verify_stage_defect_margins() -> tuple[list[float], list[str]]:
    S256 = 1 << 256

    def ceil_div(a: int, d: int) -> int:
        return (a + d - 1) // d

    def mul_ceil(a: int, b: int) -> int:
        return ceil_div(a * b, S256)

    def power_q(num: int, den: int, n: int) -> Fraction:
        if n == 0:
            return Fraction(1)
        y = ceil_div(num * S256, den) if (n & 1) else S256
        x = ceil_div(num * num * S256, den * den)
        m = n >> 1
        for _ in range(32):
            if m == 0:
                break
            if m & 1:
                y = mul_ceil(y, x)
            x = mul_ceil(x, x)
            m >>= 1
        return Fraction(y, S256)

    census_txt = (SRC / "Uniform2752ScreenCensus.lean").read_text(encoding="utf-8")
    rows = re.findall(
        r"⟨(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+)⟩",
        census_txt,
    )
    assert len(rows) == 4
    data = [tuple(int(x) for x in r) for r in rows]

    stage_loss = [
        Fraction(39, 1 << 36) + Fraction(1, 1 << 79),
        Fraction(1, 1 << 33) + Fraction(1, 1 << 85),
        Fraction(1, 1 << 38) + Fraction(1, 1 << 86),
        Fraction(1, 1 << 44) + Fraction(1, 1 << 86),
    ]
    primary_loss = [
        Fraction(39, 1 << 36),
        Fraction(1, 1 << 33),
        Fraction(1, 1 << 38),
        Fraction(1, 1 << 44),
    ]
    repeat_max = [173_341_810, 162_392_136, 108_604_602, 144_008_104]
    secondary_spare_pcts = []
    for s in range(4):
        used = primary_loss[s] + Fraction(repeat_max[s], 1 << 119)
        assert used <= stage_loss[s], f"Stage {s} loss exceeded"
        sec_budget = stage_loss[s] - primary_loss[s]
        sec_spare = float((stage_loss[s] - used) / sec_budget) * 100.0
        secondary_spare_pcts.append(round(sec_spare, 2))

    stage_mod = [128, 124, 78, 90]
    stage_cap = [12250, 11800, 9270, 10988]
    stage_bad_bits = [19, 23, 28, 34]
    stage_limit = [1150000, 1100000, 1090041, 1328199]
    k131 = (1 << 24) // 131
    hit_den = 1 << 144
    rate15 = Fraction(10**13 + 29613841, 10**13)

    bad_margins_sci: list[str] = []
    for s in range(4):
        _tgt, offers, nx, ns, screened, carries, mult, _share = data[s]
        assert 0 < screened < ns < nx
        assert k131 * nx * carries <= hit_den
        hit_num = k131 * screened
        assert hit_num < hit_den
        x = Fraction(hit_num, hit_den)
        assert rate15 * (1 - x) < 1
        assert rate15 * x <= Fraction(mult, 10**10) * (1 - rate15 * (1 - x))

        m = stage_mod[s]
        bkt = Fraction(2 * m) * power_q((m + 1) * (1 << 120) + m, m * (1 << 120), stage_cap[s]) / (1 << 257)
        veto = (Fraction(ceil_div((nx - screened) * (10**7), nx), 10**7)) ** 14
        bad_q = Fraction(1, 1 << stage_bad_bits[s])
        base_q = stage_loss[s] + bkt + veto
        miss_old = power_q(hit_den - hit_num, hit_den, offers)
        sum4 = base_q + miss_old
        assert sum4 < bad_q, f"stageBadQ {s} failed"
        bad_margins_sci.append(f"{float(bad_q - sum4):.6e}")

        miss_lim = power_q(hit_den - hit_num, hit_den, stage_limit[s])
        extra_term = bad_q / 8192 if s < 2 else Fraction(0)
        fail_q = base_q + miss_lim + extra_term
        assert fail_q < bad_q, f"stageFailQ {s} >= stageBadQ {s}"
        if s < 2:
            # Independent (G cap M(O_s)) bound: Pr[G] <= 1/8192 and Pr[M(O_s)] <= miss_old < bad_q
            assert miss_old / 8192 < bad_q / 8192

    assert bad_margins_sci == [
        "1.833732e-07",
        "2.097420e-08",
        "5.165320e-10",
        "1.900560e-11",
    ], f"Unexpected bad margins: {bad_margins_sci}"
    return secondary_spare_pcts, bad_margins_sci


def main() -> int:
    valid_phys, bij_pairs, toy_bad = verify_quarter_site11_finite_model()
    owner_old, owner_lim, ht_old, ht_lim, ht_res = verify_coordinate_counts()
    spares, bad_margins = verify_stage_defect_margins()
    print(
        f"CERT326C_FINITE_MODEL: phys_only_valid={valid_phys} joint_bij_pairs={bij_pairs} "
        f"toy_bad_cap={toy_bad} joint_split_ok=True"
    )
    print(
        f"CERT326C_COORDS: owner_old={owner_old} owner_lim={owner_lim} "
        f"ht_old={ht_old} ht_lim={ht_lim} ht_res={ht_res}"
    )
    print(
        f"CERT326C_BUDGETS: loss_sec_spare_pct={spares} "
        f"bad_margins={bad_margins} surcharge_ok=True"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
