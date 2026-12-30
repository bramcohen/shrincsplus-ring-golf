"""Standalone exact-rational and packet/prefix verification for R1 and R2 on SignerLog:
   - R1 (`ReaderRowsLog2752.md`): `SignLogImage2752` (`955d7e95...`) and 80-word capped
     `SignLogCode2752` (`eb9d8170...`) digest check; canonical endpoint query classification
     (`q_end in G2752`, `row2752 == None`, `deepPlace == None`); `judgeAddr2752` and
     `drawIdx`/`drawEmb` bijection & tag-separation across layers 0..3.
   - R2 (`ReaderShortListsLog2752.md`): exact non-draw independent slot counts `T_slot`,
     exact repeat pair counts (`< 2^28`) at both `oldWidths` and `SignerLog` `newWidths`,
     exact upward-rounded root-child 256-bucket overflow bounds `delta_old(l)` and
     `delta_new(l)`, exact `Fraction` slack check inside unmodified `Rates.loss l`
     (`Uniform2752MaskFirstFacts.lean`) for all layers l=0..3 and owner widths n=16,32,64,
     and lazy demand-driven bucket-chain vs `disc` square-order prefix equivalence tests.

Run from repository root:
    python3 -I -B docs/reduction/scripts/ReaderRowsShortLog2752.py
"""

from fractions import Fraction
from hashlib import sha256
from math import comb, isqrt
from pathlib import Path
from struct import pack
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[2] / "generators"), str(HERE.parents[2] / "tools")]
import Uniform2754WorkerThreeLogCap2752 as log_cap
import Uniform2754WorkerThreeLogTail2752 as log_tail


# ---------------------------------------------------------------------------
# 1. SignerLog image digest check (both uncapped SignLogImage2752 and 80-word capped SignLogCode2752)
# ---------------------------------------------------------------------------

def verify_signer_log_digests():
    vm = log_tail.machine()
    uncapped_words = list(vm.ops)
    assert len(uncapped_words) == 8006
    h_uncapped = sha256(pack("<8006I", *uncapped_words)).hexdigest()
    assert h_uncapped == "955d7e95a00bbb87c045ea7448fe2069c636a1e6f1a8fcae43256b5a23a025b5", h_uncapped

    # Apply the 80-word termination & root-child bucket cap from Uniform2754WorkerThreeLogCap2752
    log_cap.propose(vm, show=False)
    capped_words = list(vm.ops)
    assert len(capped_words) == 8006
    h_capped = sha256(pack("<8006I", *capped_words)).hexdigest()
    assert h_capped == "eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3", h_capped
    return h_uncapped, h_capped


# ---------------------------------------------------------------------------
# 2. PacketClassifier, OfferClass, MaskClasses & DrawSplit checks (R1 & R2)
# ---------------------------------------------------------------------------

def classify_words_2752(w0: int, w1: int):
    """Exact replica of `PacketClassifier.classifyWords` (`src/Uniform2752PacketClassifier.lean`)."""
    tag = w0 % 256
    kind = (w0 // 256) % 16
    layer = (w0 // 4096) % 16
    if tag == 231:
        deg1 = (w1 // (1 << 8)) % 64
        row = (w1 // (1 << 26)) % 64
        if deg1 == 8 and row == 1:
            return ("ringQuarter",)
        if deg1 == 8 and row == 0:
            return ("ringHalf",)
        if 1 <= deg1 <= 7 and row < 2:
            return ("ringUnary",)
        return ("other",)
    if tag == 1:
        return ("prf",)
    if tag == 4:
        return ("offer", layer % 4)
    if tag == 0:
        if w0 == 0x80003200:
            return ("pkMerge",)
        if w0 % (1 << 33) == 0x80003A00:
            return ("pkRepeat0",) if ((w0 // (1 << 33)) % 2 == 0) else ("pkRepeat1",)
        if kind == 5:
            return ("bgsOwnerRoot", (w0 // 65536) % 4096)
        if kind == 6:
            return ("bgsMerkle", (w0 // (1 << 28)) % 32, (w0 // 65536) % 4096)
        if kind == 0 and layer < 4:
            return ("wotsChain", layer, w1, (w0 // 65536) % 4096, (w0 // (1 << 28)) % 32, (w0 // (1 << 33)) % 128)
        if kind == 1 and layer < 4:
            return ("htLeafFirst", layer, w1, (w0 // 65536) % 4096)
        if kind == 9 and layer < 4:
            return ("htLeafAgain", layer, w1, (w0 // 65536) % 4096)
        if kind == 2 and layer < 4:
            return ("htMerkle", layer, w1, (w0 // 65536) % 4096, (w0 // (1 << 28)) % 32, (w0 // (1 << 33)) % 128)
        return ("other",)
    return ("other",)


def in_G2752(cls_tup: tuple) -> bool:
    k = cls_tup[0]
    if k in ("prf", "wotsChain", "pkMerge", "pkRepeat0", "pkRepeat1"):
        return True
    if k in ("htLeafFirst", "htLeafAgain", "htMerkle"):
        return cls_tup[1] == 3
    return False


def pos_addr(n: int):
    if ((n // 512) % 1024) < 992 and (n // (1 << 28)) < 412:
        return ("leaf", (n % 512, (n // 512) % 1024, (n // (1 << 19)) % 512, n // (1 << 28)))
    return None


def tree_addr(l: int, n: int):
    if l == 2 and n < 412:
        return ("top", n)
    if l == 1 and n < 512 * 412:
        return ("suffix", (n % 512, n // 512))
    if l == 0 and (n % 1024) < 992 and (n // 1024) < 512 * 412:
        return ("branch", (n % 1024, (n // 1024) % 512, (n // 1024) // 512))
    return None


def row_2752(words8: tuple):
    """Exact replica of `MaskClasses.row2752` on unframed 1-block queries (`w0 != 3`)."""
    w0, w1 = words8[0], words8[1]
    assert w0 != 3
    cls = classify_words_2752(w0, w1)
    if cls[0] in ("htLeafFirst", "htLeafAgain", "htMerkle"):
        r = tree_addr(cls[1], cls[2])
        if r is not None:
            return r
    if w0 % 256 == 4 and ((w0 // 256) % 16) < 4:
        olayer = (w0 // 256) % 16
        oleaf = w0 // 4096
        oparent = w1
        if olayer == 0:
            r = pos_addr((oleaf % 512) + 512 * oparent)
        elif olayer == 1:
            r = tree_addr(0, oleaf + 1024 * oparent)
        elif olayer == 2:
            r = tree_addr(1, oleaf + 512 * oparent)
        else:
            r = tree_addr(2, oleaf + 512 * oparent)
        if r is not None:
            return r
    if cls[0] in ("ringUnary", "ringQuarter", "ringHalf"):
        return pos_addr(w0 // 256)
    if cls[0] == "bgsOwnerRoot":
        return pos_addr(w1 % (1 << 48))
    if cls[0] == "bgsMerkle":
        return pos_addr(w1)
    return None


def deep_place_2752(words8: tuple):
    w0, w1 = words8[0], words8[1]
    if w0 == 3:
        return None
    if w0 % 256 == 231:
        row = (w1 // (1 << 26)) % 64
        if 2 <= row <= 45:
            return w0 // 256
    return None


def verify_r1_packets_and_draw_split():
    # 1. Check canonical chain endpoint queries q_end(l, n, i, j) for l=0..3
    max_trees = {3: 1, 2: 412, 1: 512 * 412, 0: 1024 * 512 * 412}
    n_leaves = {3: 412, 2: 512, 1: 992, 0: 512}
    for l in range(4):
        C_l = 21 + (l % 2)
        s_end = 41 if (l % 2 == 1) else 52
        for n in (0, max_trees[l] - 1 if l > 0 else 0):
            if l == 0:
                # pick valid branch address b < 992
                n = 991 + 1024 * (511 + 512 * 411)
            for i in (0, n_leaves[l] - 1):
                for j in range(3):
                    col = C_l - 3 + j
                    w0 = (0 << 8) + (l << 12) + (i << 16) + (col << 28) + (s_end << 33)
                    w1 = n
                    q = (w0, w1, 0, 0, 0, 0, 0, 0)
                    cls = classify_words_2752(w0, w1)
                    assert cls == ("wotsChain", l, n, i, col, s_end)
                    assert in_G2752(cls)
                    assert row_2752(q) is None
                    assert deep_place_2752(q) is None

    # 2. Check DrawSplit bijection `drawEmb` / `drawIdx` across all 4 judge layers
    sample_addrs = [
        (3, ("top", 317), 317, 0),
        (2, ("suffix", (257, 317)), 257, 317),
        (1, ("branch", (975, 257, 317)), 975, 257 + 512 * 317),
        (0, ("leaf", (511, 975, 257, 317)), 511, 975 + 1024 * (257 + 512 * 317)),
    ]
    sample_idxs = [0, 1, (1 << 128) - 1, (1 << 128) + 42, (1 << 256) - 1]

    def draw_emb(ell: int, leaf: int, parent: int, idx: int) -> tuple:
        w0 = leaf * 4096 + (4 + 256 * ell)
        w1 = parent
        w2 = idx & ((1 << 64) - 1)
        w3 = (idx >> 64) & ((1 << 64) - 1)
        w4 = (idx >> 128) & ((1 << 64) - 1)
        w5 = (idx >> 192) & ((1 << 64) - 1)
        return (w0, w1, w2, w3, w4, w5, 0, 0)

    def draw_idx(ell: int, leaf: int, parent: int, q: tuple):
        if q[0] == leaf * 4096 + (4 + 256 * ell) and q[1] == parent and q[6] == 0 and q[7] == 0:
            return q[2] + (q[3] << 64) + (q[4] << 128) + (q[5] << 192)
        return None

    for ell, expected_addr, leaf, parent in sample_addrs:
        seen_q = set()
        for idx in sample_idxs:
            q = draw_emb(ell, leaf, parent, idx)
            assert row_2752(q) == expected_addr, (ell, row_2752(q), expected_addr)
            assert not in_G2752(classify_words_2752(q[0], q[1]))
            assert deep_place_2752(q) is None
            assert draw_idx(ell, leaf, parent, q) == idx
            seen_q.add(q)
        assert len(seen_q) == len(sample_idxs)
        # Verify non-zero trailing word w6 != 0 still maps to expected_addr in J(a),
        # but decodes to `draw_idx == None` (so it cleanly enters `sp.N` without collision!)
        q_extra = (leaf * 4096 + (4 + 256 * ell), parent, 1, 2, 3, 4, 99, 0)
        assert row_2752(q_extra) == expected_addr
        assert draw_idx(ell, leaf, parent, q_extra) is None


# ---------------------------------------------------------------------------
# 3. R2 Exact Slot Counts, Repeat Pairs, Root-Child Bucket Overflow & Rates.loss l Margins
# ---------------------------------------------------------------------------

def strict_exponent(x: Fraction) -> int:
    """Return the least integer e with x < 2**e, including exact powers of two."""
    assert x > 0
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if x >= Fraction(2) ** e:
        e += 1
    assert Fraction(2) ** (e - 1) <= x < Fraction(2) ** e
    return e


def pow_up_rational(x: Fraction, exp: int, prec_bits: int = 192) -> Fraction:
    """Upward-rounded binary powering to multiples of 2^(-prec_bits), matching PhysPrefix.powUp."""
    scale = 1 << prec_bits
    def ceil_grid(val: Fraction) -> Fraction:
        num = (val.numerator * scale + val.denominator - 1) // val.denominator
        return Fraction(num, scale)
    res = Fraction(1, 1)
    base = ceil_grid(x)
    e = exp
    while e > 0:
        if e & 1:
            res = ceil_grid(res * base)
        e >>= 1
        if e > 0:
            base = ceil_grid(base * base)
    return res


def ht_rows_old_and_new():
    """Returns (old_rows, new_rows) for HT0 (idx 0, ell=1), HT1 (idx 1, ell=2), HT2 (idx 2, ell=3)."""
    old0 = ((2, 124, 898520), (4, 512, 10611), (8, 512, 2430), (16, 128, 1214),
            (32, 128, 448), (64, 32, 293), (128, 16, 129), (256, 16, 74),
            (512, 1, 64), (1024, 0, 8))
    new0 = ((2, 124, 1100000), (4, 512, 11800), (8, 512, 2540), (16, 128, 1214),
            (32, 128, 448), (64, 32, 293), (128, 16, 129), (256, 16, 74),
            (512, 1, 64), (1024, 0, 8))
    ht1 = ((2, 78, 1090041), (4, 512, 9270), (8, 512, 2283), (16, 256, 1185),
           (32, 131, 627), (64, 32, 344), (128, 17, 140), (248, 16, 81),
           (256, 1, 81), (496, 1, 69), (992, 1, 9), (1984, 0, 3))
    ht2 = ((2, 90, 1328199), (4, 512, 10988), (8, 512, 2482), (16, 128, 1237),
           (32, 120, 458), (64, 32, 293), (128, 32, 135), (256, 8, 105),
           (512, 1, 64), (1024, 0, 8))
    return {1: (old0, new0), 2: (ht1, ht1), 3: (ht2, ht2)}


def ht_stats(ell: int, rows: tuple):
    """Computes (T_slots, rep_pairs, charged_joins, mod1_joins, root_c1, root_m)."""
    n_tips = rows[-1][0] // 2
    double_tip = (ell in (2, 3))
    t_slots = 0
    rep_pairs = 0
    charged = 0
    mod1 = 0
    for h_idx in range(1, 2 * n_tips):
        _, m, cap = next((b, m, c) for b, m, c in rows if h_idx < b)
        if h_idx == 1:
            root_m = m
            continue
        if h_idx == 2:
            root_c1 = cap
        rep_pairs += comb(cap, 2)
        if m == 0:
            # tip
            t_slots += cap * (2 if double_tip else 1)
        else:
            t_slots += cap
        # Check parent join if internal node (note h_idx >= 1, here h_idx >= 2; count joins across 1..n_tips-1):
    for j_idx in range(1, n_tips):
        _, mj, _ = next((b, m, c) for b, m, c in rows if j_idx < b)
        if mj == 1:
            mod1 += 1
        elif mj > 1:
            charged += 1
    return t_slots, rep_pairs, charged, mod1, root_c1, root_m


def owner_profiles_old_and_new(n_owners: int):
    tail_map = {
        16: [(8, 616), (0, 25), (0, 5)],
        32: [(4, 162), (8, 274), (0, 17), (0, 5)],
        64: [(4, 162), (4, 77), (8, 211), (0, 15), (0, 5)],
    }[n_owners]
    old_p = [(7, 9667), (9, 2319), (9, 1183)] + tail_map
    new_p = [(7, 12250), (9, 2640), (9, 1250)] + tail_map
    return old_p, new_p


def owner_stats(prof: list):
    """Matches Uniform2754Shortage.pairs and counts total independent 256-bit slots T_slots."""
    rep_pairs = 0
    t_slots = 0
    for d, (b, m) in enumerate(prof):
        mult_lists = 1 << (d + 1)
        deg_count = 8 if b == 0 else 1
        rep_pairs += mult_lists * deg_count * comb(m, 2)
        t_slots += mult_lists * deg_count * m
    return t_slots, rep_pairs, prof[0][1], (1 << prof[0][0])


def verify_r2_rates_and_margins():
    # Exact Rates.loss l from Uniform2753ScreenRates.lean:
    rates_loss = {
        0: Fraction(39, 1 << 36) + Fraction(1, 1 << 80),
        1: Fraction(1, 1 << 33) + Fraction(1, 1 << 86),
        2: Fraction(1, 1 << 38) + Fraction(1, 1 << 86),
        3: Fraction(1, 1 << 44) + Fraction(1, 1 << 86),
    }
    delta_caps = {
        0: Fraction(1, 1 << 111),
        1: Fraction(1, 1 << 112),
        2: Fraction(1, 1 << 79),
        3: Fraction(1, 1 << 74),
    }
    ht_exponents = {1: 41, 2: 46, 3: 52}

    print("=== R2 Upper HT Rows (HT0, HT1, HT2) ===")
    ht_map = ht_rows_old_and_new()
    expected_rep_old = {1: 134653466, 2: 108604602, 3: 144008104}
    expected_charged = {1: 255, 2: 247, 3: 255}
    expected_mod1 = {1: 256, 2: 744, 3: 256}

    for ell in (1, 2, 3):
        old_r, new_r = ht_map[ell]
        ts_o, rp_o, ch_o, m1_o, c1_o, rm = ht_stats(ell, old_r)
        ts_n, rp_n, ch_n, m1_n, c1_n, _ = ht_stats(ell, new_r)
        assert rp_o == expected_rep_old[ell], (ell, rp_o)
        assert ch_o == expected_charged[ell] and ch_n == ch_o
        assert m1_o == expected_mod1[ell] and m1_n == m1_o
        assert rp_o < (1 << 28) and rp_n < (1 << 28)

        # Root-child 256-bucket overflow bound: 2 * m * (1 + 1/m + 2^-120)^c / 2^257
        p_hit = Fraction(1, rm) + Fraction(1, 1 << 120)
        d_old = 2 * rm * pow_up_rational(1 + p_hit, c1_o) / (1 << 257)
        d_new = 2 * rm * pow_up_rational(1 + p_hit, c1_n) / (1 << 257)
        assert d_old <= d_new < delta_caps[ell]

        exp_l = ht_exponents[ell]
        join_short = Fraction(255 * 1023, 1 << (exp_l + 10))
        # Incomplete residue-block remainder across all non-root slots on 2^120 mod m (m <= 512):
        # Each non-power-of-2 modulus <= 512 has incomplete tail < m / 2^120 < 2^-111 per slot;
        # JoinTails.Cover allocates `1 / 2^87` for remainder and `1 / 2^86` for other (repeats).
        rem_bound = Fraction(ts_o * 512, 1 << 120)
        assert rem_bound < Fraction(1, 1 << 87)
        rep_bound_old = Fraction(rp_o, 1 << 119)
        rep_bound_new = Fraction(rp_n, 1 << 119)
        assert rep_bound_old < Fraction(1, 1 << 91)
        assert rep_bound_new < Fraction(1, 1 << 91)

        # Note: bucket overflow d_old (or even d_new!) + rem_bound fits inside `1 / 2^(exp_l - 8)`
        # AND (rem_bound + rep_bound + d_new) ALSO fits inside `1 / 2^86` for ell=1, while for ell=2,3
        # join_short + rem_bound + d_new < 1 / 2^(exp_l - 8)! Let's check BOTH!
        assert join_short + Fraction(1, 1 << 87) + d_new <= Fraction(1, 1 << (exp_l - 8)), f"Priced budget overflow at ell={ell}"
        total_short_pr = join_short + rem_bound + rep_bound_old + d_old
        total_short_pr_new = join_short + rem_bound + rep_bound_new + d_new
        assert total_short_pr <= total_short_pr_new < rates_loss[ell]
        slack = rates_loss[ell] - total_short_pr
        print(f"  ell={ell} (HT{ell-1}): T_slots(old/new)={ts_o}/{ts_n} | repPairs(old/new)={rp_o}/{rp_n} (<2^28) | "
              f"delta_old<2^{strict_exponent(d_old)} | delta_new<2^{strict_exponent(d_new)} | slack_below_Rates.loss={float(slack):.3e}")

    print("=== R2 Owner Rows (ell=0, widths n=16, 32, 64) ===")
    expected_owner_units = {16: 39, 32: 17, 64: 27}
    expected_owner_rep = {16: 112897970, 32: 111270690, 64: 111633538}
    for n_ow in (16, 32, 64):
        old_p, new_p = owner_profiles_old_and_new(n_ow)
        ts_o, rp_o, c1_o, rm = owner_stats(old_p)
        ts_n, rp_n, c1_n, _ = owner_stats(new_p)
        assert rp_o == expected_owner_rep[n_ow]
        assert rp_o < (1 << 28) and rp_n < (1 << 28)

        p_hit = Fraction(1, rm) + Fraction(1, 1 << 120)  # exact 1/128 actually, since 128 | 2^120!
        d_old = 2 * rm * pow_up_rational(1 + p_hit, c1_o) / (1 << 257)
        d_new = 2 * rm * pow_up_rational(1 + p_hit, c1_n) / (1 << 257)
        assert d_old <= d_new < delta_caps[0]

        join_short = Fraction(expected_owner_units[n_ow] * 1023, 1 << 46)
        rep_bound_old = Fraction(rp_o, 1 << 119)
        rep_bound_new = Fraction(rp_n, 1 << 119)
        assert rep_bound_old < Fraction(1, 1 << 91) and rep_bound_new < Fraction(1, 1 << 91)
        assert rep_bound_new + d_new < Fraction(1, 1 << 80)

        total_short_pr = join_short + rep_bound_old + d_old
        total_short_pr_new = join_short + rep_bound_new + d_new
        assert total_short_pr <= total_short_pr_new < rates_loss[0]
        slack = rates_loss[0] - total_short_pr
        print(f"  n={n_ow:2d}: T_slots(old/new)={ts_o}/{ts_n} | repPairs(old/new)={rp_o}/{rp_n} (<2^28) | "
              f"delta_old<2^{strict_exponent(d_old)} | delta_new<2^{strict_exponent(d_new)} | slack_below_Rates.loss={float(slack):.3e}")


# ---------------------------------------------------------------------------
# 4. Lazy Demand-Driven Capped Bucket-Chain Machine vs Old-Width `disc` Prefix Check
# ---------------------------------------------------------------------------

def disc_square_pairs(xs: list, ys: list, mod_m: int, max_half_steps: int) -> list:
    """Exact replica of `Match.disc` alternating square order."""
    out = []
    for step in range(max_half_steps):
        j = step >> 1
        b = step & 1
        if b == 0:
            if j >= len(xs):
                break
            sup = xs[j]
            for idx_p in range(min(j, len(ys))):
                if (sup % mod_m) == (ys[idx_p] % mod_m):
                    out.append((sup, ys[idx_p]))
        else:
            if j >= len(ys):
                break
            sup = ys[j]
            for idx_p in range(min(j + 1, len(xs))):
                if (xs[idx_p] % mod_m) == (sup % mod_m):
                    out.append((xs[idx_p], sup))
    return out


def sim_capped_log_root(raw_L0: list, raw_L1: list, raw_R0: list, raw_R1: list,
                        old_c2: int, new_c2: int, m1: int,
                        old_c1: int, new_c1: int, m0: int,
                        u0_old: int, u0_new: int, bucket_cap: int):
    """Simulates a 2-level SignLogCode2752 tree with:
       - installed capacities at least as large as the reference capacities,
       - `Full -> Miss` at nonroot frames,
       - deeper `x26` twin veto,
       - root-child per-residue linked bucket chains (`0x3be8/0x3c18/0x3c54`) with `bucket_cap`
         overflow -> `Miss` and root-child twin -> `Miss`,
       and compares its emitted root pairs against the static `old_c` prefix predicate `short_old`!"""
    # 1. Static `old` prefix check (`short` in R2):
    has_dup_d2 = (len(set(raw_L0[:old_c2])) < old_c2 or len(set(raw_L1[:old_c2])) < old_c2 or
                  len(set(raw_R0[:old_c2])) < old_c2 or len(set(raw_R1[:old_c2])) < old_c2)
    join_L_old = [x * 1000 + y for (x, y) in disc_square_pairs(raw_L0[:old_c2], raw_L1[:old_c2], m1, 2 * old_c2)]
    join_R_old = [x * 1000 + y for (x, y) in disc_square_pairs(raw_R0[:old_c2], raw_R1[:old_c2], m1, 2 * old_c2)]
    short_d1 = (len(join_L_old) < old_c1 or len(join_R_old) < old_c1)
    L_old = join_L_old[:old_c1]
    R_old = join_R_old[:old_c1]
    has_dup_d1 = (len(set(L_old)) < len(L_old) or len(set(R_old)) < len(R_old))
    ovf_L = any(sum(1 for v in L_old if (v % m0) == r) > bucket_cap for r in range(m0))
    ovf_R = any(sum(1 for v in R_old if (v % m0) == r) > bucket_cap for r in range(m0))
    root_pairs_old = disc_square_pairs(L_old, R_old, m0, 2 * old_c1)
    short_root = (len(root_pairs_old) < u0_old)

    is_short = (has_dup_d2 or short_d1 or has_dup_d1 or ovf_L or ovf_R or short_root)

    # 2. Dynamic demand-driven SignLogCode2752 execution with enlarged `new_c` and bucket chains:
    x26_veto = False
    aborted_miss = False

    def make_tip_supplier(arr, lim):
        idx = 0
        seen = []
        def pull():
            nonlocal idx, x26_veto, aborted_miss
            if idx >= lim:
                aborted_miss = True
                return None
            val = arr[idx]
            idx += 1
            if val in seen:
                x26_veto = True
            seen.append(val)
            return val
        return pull, seen

    pL0, sL0 = make_tip_supplier(raw_L0, new_c2)
    pL1, sL1 = make_tip_supplier(raw_L1, new_c2)
    pR0, sR0 = make_tip_supplier(raw_R0, new_c2)
    pR1, sR1 = make_tip_supplier(raw_R1, new_c2)

    def make_root_child(p0, s0, p1, s1, lim):
        step = 0
        cur = 0
        entries = []
        buckets = {r: [] for r in range(m0)}  # residue -> list of values in insertion order!
        def pull():
            nonlocal step, cur, aborted_miss
            if len(entries) >= lim:
                aborted_miss = True
                return None
            while True:
                j = step >> 1
                b = step & 1
                if cur == 0:
                    v_new = p0() if b == 0 else p1()
                    if aborted_miss:
                        return None
                sup_list = s0 if b == 0 else s1
                part_list = s1 if b == 0 else s0
                sup_val = sup_list[j]
                end_p = j + b
                found = None
                while cur < end_p:
                    pv = part_list[cur]
                    cur += 1
                    if (sup_val % m1) == (pv % m1):
                        found = (sup_val * 1000 + pv) if b == 0 else (pv * 1000 + sup_val)
                        break
                if found is None:
                    step += 1
                    cur = 0
                    continue
                # Append at 0x3c54: check bucket chain for twin and bucket_cap!
                res = found % m0
                bchain = buckets[res]
                cnt_left = bucket_cap
                for prev_v in bchain:
                    if prev_v == found:
                        aborted_miss = True
                        return None
                    cnt_left -= 1
                    if cnt_left == 0:
                        aborted_miss = True
                        return None
                bchain.append(found)
                entries.append(found)
                return found
        return pull, entries, buckets

    pL, eL, bL = make_root_child(pL0, sL0, pL1, sL1, new_c1)
    pR, eR, bR = make_root_child(pR0, sR0, pR1, sR1, new_c1)

    # Root demand loop using bucket chains (`0x3c18`) up to u0_old offers:
    emitted = []
    r_step = 0
    r_bpos = -1  # -1 means CUR == 0 before descending to supplying child
    while len(emitted) < u0_old and not aborted_miss:
        j = r_step >> 1
        b = r_step & 1
        if r_bpos == -1:
            _ = pL() if b == 0 else pR()
            if aborted_miss:
                break
            r_bpos = 0
        sup_val = eL[j] if b == 0 else eR[j]
        opp_bchain = bR[sup_val % m0] if b == 0 else bL[sup_val % m0]
        # Note: opposite child is frozen during partner walk, so all entries currently in opp_bchain
        # have index < j + b!
        if r_bpos < len(opp_bchain):
            pv = opp_bchain[r_bpos]
            r_bpos += 1
            pair = (sup_val, pv) if b == 0 else (pv, sup_val)
            emitted.append(pair)
        else:
            r_step += 1
            r_bpos = -1

    if not is_short:
        assert not aborted_miss, "Aborted with Miss despite not short!"
        assert not x26_veto, "x26 twin veto set despite not short!"
        assert len(eL) <= old_c1 and len(eR) <= old_c1
        assert len(sL0) <= old_c2 and len(sL1) <= old_c2 and len(sR0) <= old_c2 and len(sR1) <= old_c2
        assert emitted == root_pairs_old[:u0_old], f"Order mismatch: {emitted} != {root_pairs_old[:u0_old]}"
    return is_short


def verify_prefix_simulation():
    # Force the very last match in both squares. Every nonroot frame
    # can end full without a single demand at an out-of-range index.
    assert not sim_capped_log_root(
        *(list(range(16)) for _ in range(4)),
        old_c2=16, new_c2=16, m1=1,
        old_c1=256, new_c1=256, m0=1,
        u0_old=256**2, u0_new=256**2, bucket_cap=256,
    )
    # With 257 distinct records of the same tag the static check must fail.
    assert sim_capped_log_root(
        *(list(range(17)) for _ in range(4)),
        old_c2=17, new_c2=17, m1=1,
        old_c1=257, new_c1=257, m0=1,
        u0_old=257**2, u0_new=257**2, bucket_cap=256,
    )
    # Deterministic PRNG sweep over 2,500 synthetic trees with both equal and enlarged capacities and small bucket cap
    state = 0x123456789ABCDEF1
    def next_u32():
        nonlocal state
        state ^= (state << 13) & ((1 << 64) - 1)
        state ^= (state >> 7)
        state ^= (state << 17) & ((1 << 64) - 1)
        return state & 0xFFFFFFFF

    non_short_tested = 0
    short_tested = 0
    for _ in range(2500):
        # Use 10-bit values so duplicates, shortages, and bucket overflows (>3 in mod 3) all get exercised,
        # while majority of trials are non-short!
        arrs = [[(next_u32() % 509) for _ in range(9)] for _ in range(4)]
        sh = sim_capped_log_root(
            arrs[0], arrs[1], arrs[2], arrs[3],
            old_c2=5, new_c2=8, m1=2,
            old_c1=5, new_c1=8, m0=3,
            u0_old=4, u0_new=7, bucket_cap=3,
        )
        same_width = sim_capped_log_root(
            *arrs, old_c2=5, new_c2=5, m1=2,
            old_c1=5, new_c1=5, m0=3,
            u0_old=4, u0_new=4, bucket_cap=3,
        )
        assert same_width == sh
        if sh:
            short_tested += 1
        else:
            non_short_tested += 1
    assert non_short_tested > 500 and short_tested > 200, (non_short_tested, short_tested)
    print(f"=== Prefix & Bucket-Chain Simulation: {non_short_tested} non-short + {short_tested} short trees ALL PASSED ===")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    h_u, h_c = verify_signer_log_digests()
    print(f"SignerLog SHA-256 verified: uncapped={h_u[:12]}... capped={h_c[:12]}...")
    verify_r1_packets_and_draw_split()
    print("R1 canonical chain endpoints (in G2752) & DrawSplit bijection (layers 0..3): PASS")
    verify_r2_rates_and_margins()
    verify_prefix_simulation()
    print("ALL R1 & R2 SIGNERLOG CHECKS PASSED.")
