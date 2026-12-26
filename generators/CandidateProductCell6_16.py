"""Generate and check the 12-module (q = 6, u = 16) Product cell CellTableC data for Lean decide +kernel.

Emits twelve Lean 4 modules (each targeting ~8 GB RAM in its own process) for Product cell
(q, u) = (6, 16) (k = 0 : Fin 3, i = 5 : Fin 28) against Uniform2752FinalPProductCellTableC:
  1. src/Uniform2752FinalPProductCell6_16Defs.lean: all definitions (with hex-packed List Nat
     rank-group literals), eval% sub-banks and block banks, root-fiber carriers
     (C6_16, ν6_16, Z6_16, hZ_6_16), and receipt-parameterized builders
     cellTable6_16OfReceipt / cellTable6_16FromReceipt;
  2. src/Uniform2752FinalPProductCell6_16GBankA.lean: gBank slices 0..15 (gSub_eq_0..15);
  3. src/Uniform2752FinalPProductCell6_16GBankB.lean: gBank slices 16..31 (gSub_eq_16..31);
  4..7. src/Uniform2752FinalPProductCell6_16EBankA1..A4.lean: eBank slices 0..31 (8 eSub_eq lemmas each);
  8..11. src/Uniform2752FinalPProductCell6_16EBankB1..B4.lean: eBank slices 32..63 (8 eSub_eq lemmas each);
  12. src/Uniform2752FinalPProductCell6_16Data.lean: imports Defs + GBankA..B + EBankA1..B4,
      assembles gBank6_16_eq and eBank6_16_eq via zero-rw congruence trees, verifies split
      wf_ok_*, step_ok_* (<= 6,000 raw shifts/slice), and guard_ok_* under Elab.async false,
      and constructs receipt6_16, cellTable6_16Of, and cellTable6_16.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import accumulate
from math import comb
from pathlib import Path
import sys

from . import CandidatePinnedBounds as pinned
from . import CandidateProduct as product
from . import CandidateProductRows as product_rows

Q_CELL = 6
U_CELL = 16
SHAPES_6_16 = (0, 1, 4, 5)
STRIDE = 144
POS_LANES = product.LANES - 1
PAD_HI_SLOTS = 20
PAD_TOTAL_SLOTS = 4 + POS_LANES + PAD_HI_SLOTS  # 72 slots (covers offset < 24, i < 48)
SLOT_MASK = (1 << STRIDE) - 1
PANEL_ONES = sum(1 << (STRIDE * i) for i in range(POS_LANES))
PANEL_MASK = (1 << (STRIDE * POS_LANES)) - 1
OUT_PANEL_MASK = ((1 << (STRIDE - 68)) - 1) * PANEL_ONES
ROUND_68 = ((1 << 68) - 1) * PANEL_ONES
PAD_LO_ONES = sum(1 << (STRIDE * i) for i in range(4))
PAD_HI_ONES = sum(1 << (STRIDE * i) for i in range(PAD_HI_SLOTS))
MAX_RAW_SHIFTS_PER_SLICE = 6000

MODULE_RELPATHS = (
    "src/Uniform2752FinalPProductCell6_16Defs.lean",
    "src/Uniform2752FinalPProductCell6_16GBankA.lean",
    "src/Uniform2752FinalPProductCell6_16GBankB.lean",
    "src/Uniform2752FinalPProductCell6_16EBankA1.lean",
    "src/Uniform2752FinalPProductCell6_16EBankA2.lean",
    "src/Uniform2752FinalPProductCell6_16EBankA3.lean",
    "src/Uniform2752FinalPProductCell6_16EBankA4.lean",
    "src/Uniform2752FinalPProductCell6_16EBankB1.lean",
    "src/Uniform2752FinalPProductCell6_16EBankB2.lean",
    "src/Uniform2752FinalPProductCell6_16EBankB3.lean",
    "src/Uniform2752FinalPProductCell6_16EBankB4.lean",
    "src/Uniform2752FinalPProductCell6_16Data.lean",
)

EXPECTED_F_6_16 = Fraction(
    8965756864335268901230765,
    822752278660603021077484591278675252491367932816789931674304512,
)
EXPECTED_M0_6_16 = Fraction(
    191798666952667651938049439,
    1645504557321206042154969182557350504982735865633579863348609024,
)
EXPECTED_Q_6_16 = Fraction(
    11820123618390484178265341,
    1234128417990904531616226886918012878737051899225184897511456768,
)


def pad_panel_72(top, panel):
    """Pad 48-lane panel with 4 low copies of top and 20 high copies of lane 48 (72 slots)."""
    hi = (panel >> (STRIDE * 47)) & SLOT_MASK
    return (panel << (STRIDE * 4)) + PAD_LO_ONES * top + ((PAD_HI_ONES * hi) << (STRIDE * 52))


def supported(q, j, s):
    """Exact mirror of Uniform2754.ChainDetailed.Product.Supported q j s."""
    k, x, y, h, w = s
    if not (j <= 11 and k <= min(q, 8) and k + x + y + h + w <= min(q, 9)):
        return False
    if j == 0:
        return 1 <= k and x == 0 and y == 0 and h == 0 and w == 0
    if j == 1:
        return h == 0 and w == 0
    if j == 2:
        return w == 0
    if j == 3 or j == 11:
        return True
    return w == 0 or w == min(q, 9) - k - x - y - h


def mix_skip(d, n, a):
    """Exact mirror of Uniform2754.ChainCompact.Mix.skip d n a."""
    return comb(n + d, d) - comb(n - a + d, d)


def mix_rank(n, s):
    """Exact mirror of Uniform2754.ChainCompact.Mix.rank n s (< C(n+5, 5))."""
    k, x, y, h, w = s
    return (
        mix_skip(5, n, k)
        + mix_skip(4, n - k, x)
        + mix_skip(3, n - k - x, y)
        + mix_skip(2, n - k - x - y, h)
        + w
    )


def clamp_lane(r, d):
    """Exact mirror of Uniform2754.ChainDetailed.Product.cl r d."""
    return 0 if r == 0 else min(48, max(0, r + d))


MASK_60 = (1 << 60) - 1


def encode_edge_pack(edge):
    """Pack (a, b, wts21) into one Nat: a | (b << 4) | (mask << 8) | (nz_weights << 29)."""
    a, b, wts = edge
    if not (0 <= a < 16 and 0 <= b < 16):
        raise ValueError(f"out-of-range 4-bit edge endpoints: a={a}, b={b}")
    if len(wts) != 21:
        raise ValueError(f"expected 21 edge weights, got {len(wts)}")
    mask = 0
    packed_nz = 0
    pos = 0
    for idx, wt in enumerate(wts):
        if wt < 0 or wt >= (1 << 60):
            raise ValueError(f"out-of-range 60-bit edge weight: {wt}")
        if wt:
            mask |= 1 << idx
            packed_nz |= wt << (60 * pos)
            pos += 1
    return a | (b << 4) | (mask << 8) | (packed_nz << 29)


def decode_edge_pack(pack):
    """Exact mirror of Lean unpackCompactEdge."""
    if pack < 0:
        raise ValueError(f"negative packed edge: {pack}")
    a = pack & 15
    b = (pack >> 4) & 15
    mask = (pack >> 8) & 0x1FFFFF
    rest = pack >> 29
    wts = []
    for idx in range(21):
        if (mask >> idx) & 1:
            wts.append(rest & MASK_60)
            rest >>= 60
        else:
            wts.append(0)
    if rest != 0:
        raise ValueError("trailing bits in packed edge literal")
    return (a, b, tuple(wts))


def encode_group_packs(group):
    """Encode [(a, b, wts21), ...] into a list of packed nonnegative integers."""
    return [encode_edge_pack(edge) for edge in group]


def decode_group_packs(packs):
    """Exact mirror of Lean parseRankGroup."""
    return [decode_edge_pack(pack) for pack in packs]


def build_tables_6_16():
    """Build survivor rows and k + m <= 6 rank rows for shapes used by (6, 16)."""
    survivors = {}
    edges = {}
    for shape in range(len(product_rows.SHAPES)):
        points = list(product_rows.corners(shape))
        unmarked = Counter()
        start = product_rows.SHAPES[shape][2]
        for coeff, full, windows in points:
            unmarked[product_rows.profile(start, full, windows, 0, product_rows.RATES[0])] += coeff
        for key, row in product_rows.survivors(unmarked, shape).items():
            survivors[shape, *key] = row
        if shape not in SHAPES_6_16:
            continue

        def counts_capped(profiles, marked, masked):
            result = defaultdict(int)
            for z, coeff in profiles.items():
                if not coeff:
                    continue
                center = [(1, 0, z[0], 0), (0, 1, z[1], 0), (0, 0, z[2], 0)]
                free = [(1, 0, z[3] - z[9], z[9]), (0, 1, z[4] - z[10], z[10]), (0, 0, z[5], 0)]
                entrants = {(0, 0): coeff}
                if marked:
                    entrants = product_rows.multiply(
                        entrants,
                        [(1, 0, z[6] - z[11], z[11]), (0, 1, z[7] - z[12], z[12]), (0, 0, z[8], 0)],
                    )
                for m in range(int(marked), min(5, Q_CELL + 1)):
                    poly = entrants
                    for k in range(Q_CELL + 1 - m):
                        if not masked or (k and m):
                            for (a, b), val in poly.items():
                                if not masked or a + b < k + m:
                                    result[k, m, a, b] += val
                        if k < Q_CELL - m:
                            poly = product_rows.multiply(poly, center)
                    if m < min(4, Q_CELL):
                        entrants = product_rows.multiply(entrants, free)
            return result

        def prefixes_capped(role):
            total = shifted = None
            for mask in range(0, 16 if shape else 1, 2):
                if role == mask == 0:
                    profiles = unmarked
                else:
                    profiles = Counter()
                    for coeff, full, windows in points:
                        profiles[product_rows.profile(start, full, windows, mask, product_rows.RATES[role])] += coeff
                parts = counts_capped(profiles, role != 0, mask != 0)
                if not mask:
                    total = parts
                    shifted = parts.copy()
                else:
                    sign = (-1) ** mask.bit_count()
                    for key, value in parts.items():
                        shifted[key] += sign * value
            u_base = product_rows.U
            for key, value in total.items():
                k, m, a, b = key
                all_bins = value % (u_base - 1)
                packed = shifted[key] if k and a + b < k + m else 0
                bins = []
                for _ in range(16):
                    packed, digit = divmod(packed, u_base)
                    bins.append(digit)
                flat = all_bins - sum(bins)
                if packed or flat < 0 or all_bins % 2048:
                    raise ValueError(f"invalid exit coefficients: {shape}, {role}, {key}")
                if all_bins:
                    yield key, list(accumulate([flat, *bins]))

        folded = {}
        for role in range(1 if shape < 4 else 6):
            for key, prefix in prefixes_capped(role):
                index = (min(role, 2), *key)
                folded[index] = list(map(max, folded[index], prefix)) if index in folded else prefix
        for key, val in folded.items():
            edges[shape, *key] = product_rows.rounded(shape, key[1:], val)
    return survivors, edges


def compute_store_6_16(survivors=None, edges=None):
    """Compute and verify full (V, O, G) on all 3,576 Supported 6 j s states."""
    if survivors is None or edges is None:
        survivors, edges = build_tables_6_16()

    gen_states = [
        (k, x, y, h, w)
        for k in range(7)
        for x in range(7 - k)
        for y in range(7 - k - x)
        for h in range(7 - k - x - y)
        for w in range(7 - k - x - y - h)
    ]
    if [mix_rank(Q_CELL, s) for s in gen_states] != list(range(comb(Q_CELL + 5, 5))):
        raise ValueError("genStates6 does not match Mix.rank 6 order 0..461")

    supp_by_j = {j: [s for s in gen_states if supported(Q_CELL, j, s)] for j in range(12)}
    _, radius = product.scalar(Q_CELL, U_CELL, survivors)
    guard_table = {k: pinned.guard_fee_inputs(Q_CELL, k) for k in range(Q_CELL + 1)}

    edge_groups = defaultdict(list)
    for (shape, role, k, m, a, b), weights in sorted(edges.items()):
        if any(w < 0 for w in weights):
            raise ValueError(f"negative rank weight at {(shape, role, k, m, a, b)}")
        edge_groups[shape, role, k, m].append((a, b, tuple(weights)))

    v_page = {}
    g_num = {}
    g_den = {}
    o_pay = {}
    o_terms = {}
    o_items = {}
    active_groups = set()

    for s in supp_by_j[11]:
        k, x, y, h, w = s
        n = Q_CELL - k - x - y - h
        dist = product.arrivals(h, w, n - w, True)
        den = (1 << 204) * ((2048 * 39) ** (n + h))
        nums = tuple(sum(a * b for a, b in zip(dist, lane)) for lane in guard_table[k])
        g_den[s] = den
        g_num[s] = nums
        v_page[11, s] = tuple(-(-num // den) for num in nums)

    for j in range(10, -1, -1):
        shape, _ = product.block(j, U_CELL)
        for s in supp_by_j[j]:
            k, x, y, h, w = s
            pay, terms = product.offers(Q_CELL, U_CELL, j, k, x, y, h, w, radius)
            o_pay[j, s] = pay
            o_terms[j, s] = tuple(terms)
            items = []
            for m, role, older, shift, wt in terms:
                if shift > 4:
                    raise ValueError(f"unexpected shift > 4: {shift}")
                active_groups.add((shape, role, k, m))
                succ = []
                for a, b, wts in edge_groups[shape, role, k, m]:
                    ns = (k + m - a - b, y + b, a, x, older)
                    if not supported(Q_CELL, j + 1, ns):
                        raise ValueError(f"unsupported successor {ns} at j={j}, s={s}")
                    succ.append((ns, wts))
                items.append((wt, shift, tuple(succ)))
            o_items[j, s] = tuple(items)

            # Exact structural-recursion 144-bit SIMD evaluation with direct (sIdx + shift).
            acc_top = pay
            acc_panel = pay * PANEL_ONES
            for wt, shift, succ in items:
                ctop = cpanel = 0
                for ns, wts in succ:
                    vn = v_page[j + 1, ns]
                    np_raw = sum(vn[r] << (STRIDE * (r - 1)) for r in range(1, product.LANES))
                    npad = pad_panel_72(vn[0], np_raw)
                    sh_top = 0
                    sh_panel = 0
                    for idx in range(1, 21):
                        if wts[idx]:
                            s_idx = idx - 1
                            sh_top += wts[idx] * vn[0]
                            sh_panel += wts[idx] * ((npad >> (STRIDE * (s_idx + shift))) & PANEL_MASK)
                    ctop += wts[0] * vn[0] + sh_top
                    cpanel += (wts[0] * vn[0] * PANEL_ONES + sh_panel)
                acc_top += wt * ctop
                acc_panel += wt * cpanel
            if acc_top + (1 << 68) > (1 << STRIDE):
                raise OverflowError(f"144-bit SIMD overflow at j={j}, s={s}")
            out_top = -(-acc_top >> 68)
            out_panel = ((acc_panel + ROUND_68) >> 68) & OUT_PANEL_MASK
            v_simd = (out_top,) + tuple((out_panel >> (STRIDE * (r - 1))) & SLOT_MASK for r in range(1, 49))
            v_page[j, s] = v_simd

    return {
        "all_states": gen_states,
        "supp_by_j": supp_by_j,
        "radius": radius,
        "guard_table": guard_table,
        "edge_groups": {g: edge_groups[g] for g in sorted(active_groups)},
        "V": v_page,
        "G_num": g_num,
        "G_den": g_den,
        "O_pay": o_pay,
        "O_terms": o_terms,
        "O_items": o_items,
    }


def compute_step_slices(store, max_raw_shifts=MAX_RAW_SHIFTS_PER_SLICE):
    """Partition ranks 0..461 per block j = 0..10 so each slice has <= max_raw_shifts shifts."""
    gen_states = store["all_states"]
    o_items = store["O_items"]
    n_states = len(gen_states)
    slices_by_j = {}
    for j in range(11):
        slices = []
        lo = 0
        raw = 0
        for rnk, s in enumerate(gen_states):
            s_raw = sum(
                1
                for _wt, _shift, succ in o_items.get((j, s), ())
                for _ns, wts in succ
                for w in wts[1:]
                if w > 0
            )
            if s_raw > max_raw_shifts:
                raise ValueError(f"single state exceeds max_raw_shifts at j={j}, s={s}: {s_raw}")
            if raw > 0 and raw + s_raw > max_raw_shifts:
                slices.append((lo, rnk))
                lo = rnk
                raw = s_raw
            else:
                raw += s_raw
        slices.append((lo, n_states))
        slices_by_j[j] = slices
    return slices_by_j


def verify_receipt_6_16(store):
    """Verify every Receipt 6 V O G field, 72-slot 144-bit pad invariant, and exact cell outputs."""
    supp_by_j = store["supp_by_j"]
    v_page = store["V"]
    g_num = store["G_num"]
    g_den = store["G_den"]
    o_pay = store["O_pay"]
    o_items = store["O_items"]
    guard_table = store["guard_table"]

    if sum(len(v) for v in supp_by_j.values()) != 3576:
        raise ValueError("expected 3,576 total Supported 6 j s states")

    # 1. Verify hex-packed Nat edge round-trip on all 129 active groups.
    for group in store["edge_groups"].values():
        packs = encode_group_packs(group)
        if any(p < 0 for p in packs) or decode_group_packs(packs) != group:
            raise ValueError("packed Nat edge group round-trip failed")

    # 2. Verify pure-Nat Lean guardFee6 formula matches guard_table across all 7 * 5 * 49 triples.
    means, tails = product.guard_laws()
    unit0 = product.unit_cap(745)
    base_1 = (pinned.B_CUT / unit0) * 16 * (2 ** 44) * Fraction(1, Q_CELL * (2 ** 16))
    b_num, b_den = base_1.numerator, base_1.denominator
    for k in range(Q_CELL + 1):
        for t in range(5):
            m_frac = means.get((k, t), Fraction(1))
            m_n, m_d = m_frac.numerator, m_frac.denominator
            for r in range(49):
                if r == 0 or k == 0:
                    sim_g = ((m_n << 244) + m_d - 1) // m_d
                else:
                    th_n = k * b_num * (1 << r)
                    th_d = b_den
                    if (k, t) in tails:
                        hist = tails[k, t]
                        tot = hist.total()
                        acc_h = 0
                        for x, cnt in hist.items():
                            if x * th_d <= 2 * th_n * 1020:
                                f_s = x * x * th_d * th_d
                            else:
                                f_s = (x * th_d - th_n * 1020) * 4 * th_n * 1020
                            acc_h += cnt * f_s
                        den_h = tot * 4 * th_n * th_d * 1040400
                        sim_g = ((acc_h << 244) + den_h - 1) // den_h
                    else:
                        f1 = th_d * th_d if th_d <= 2 * th_n else (th_d - th_n) * 4 * th_n
                        den_m = m_d * 4 * th_n * th_d
                        sim_g = (((m_n * f1) << 244) + den_m - 1) // den_m
                if sim_g != guard_table[k][r][t]:
                    raise ValueError(f"Lean guardFee6 mismatch at k={k}, t={t}, r={r}")

    # 3. Verify pure-Nat Lean rawOffers6_16 formula matches O_pay and O_terms on all 3,114 states.
    alpha_map = {0: (0, 1), 1: (16, 15), 2: (16, 15), 3: (31, 30), 4: (481, 480)}
    quota_cache = {seen: product.quota(Q_CELL, U_CELL, seen) for seen in range(Q_CELL + 1)}
    radius = store["radius"]
    for j in range(11):
        a_num, a_den = alpha_map.get(j, (1, 1))
        prec = 40 + 12 * (10 - j) + 80
        for s in supp_by_j[j]:
            k, x, y, h, w = s
            n = 6 - k - x - y - h
            sel = [1]
            for _ in range(w):
                sel = [a + 2 * b for a, b in zip(sel + [0], [0] + sel)]
            for _ in range(n - w):
                sel = [a_den * a + a_num * b for a, b in zip(sel + [0], [0] + sel)]
            sel_den = a_den ** (n - w)
            drop_num = 0
            sim_terms = []
            for t, z in enumerate(sel):
                if z == 0:
                    continue
                for l in range(h + 1):
                    m, rem = t + l, h - l
                    if k + m > 8 or m > 4 or 6 - n + t > 9:
                        drop_num += z * comb(h, l) * (4 ** l) * (111 ** rem) * (100 ** (h - rem)) * radius[j, k, m]
                    else:
                        if t == 1 and l == 0:
                            raw = [(0, (n - w) * a_num * 40, a_den * 39), (1, w * a_num * 40, a_den * 39)]
                        else:
                            mult = 4 ** l if l >= 2 else 1
                            raw = [(2 if l == 1 else 0, z * comb(h, l) * (40 ** m) * mult, sel_den * (39 ** m))]
                        max_w = 6 - k - x - y - m
                        if 3 <= j <= 9 and 0 < rem < max_w:
                            chord = [(0, max_w - rem, max_w), (max_w, rem, max_w)]
                        else:
                            chord = [(rem, 1, 1)]
                        if j == 3:
                            mix = [
                                (sh, qwt.numerator, qwt.denominator)
                                for sh, qwt in enumerate(quota_cache[min(6, 6 - n + w + t)])
                                if qwt
                            ]
                        else:
                            mix = [(0, 1, 1)]
                        for role, w_n, w_d in raw:
                            if w_n == 0:
                                continue
                            for older, s_n, s_d in chord:
                                if s_n == 0:
                                    continue
                                for shift, p_n, p_d in mix:
                                    if p_n == 0:
                                        continue
                                    wt = ((w_n * s_n * p_n) * (1 << 20) + (w_d * s_d * p_d) - 1) // (w_d * s_d * p_d)
                                    sim_terms.append((m, role, older, shift, wt))
            pay_num = drop_num * (40 ** n) * (111 ** (2 * (x + y)))
            pay_den = sel_den * (100 ** h) * (39 ** n) * (100 ** (2 * (x + y))) * (1 << (244 - prec))
            sim_pay = (pay_num + pay_den - 1) // pay_den
            if sim_pay != o_pay[j, s] or tuple(sim_terms) != store["O_terms"][j, s]:
                raise ValueError(f"Lean rawOffers6_16 mismatch at j={j}, s={s}")

    # 4. Verify all Receipt 6 V O G obligations + 72-slot 144-bit pad invariant on all 3,576 states.
    for j in range(12):
        for s in supp_by_j[j]:
            v = v_page[j, s]
            if any(x < 0 or x >= (1 << STRIDE) for x in v):
                raise ValueError(f"Receipt.nz / 144-bit bound failed at j={j}, s={s}")
            for r in range(48):
                if v[r + 1] > v[r]:
                    raise ValueError(f"Receipt.anti failed at j={j}, s={s}, r={r}")
            panel = sum(v[r] << (STRIDE * (r - 1)) for r in range(1, 49))
            pad = pad_panel_72(v[0], panel)
            for slot_k in range(PAD_TOTAL_SLOTS):
                got = (pad >> (STRIDE * slot_k)) & SLOT_MASK
                exp = v[0] if slot_k < 4 else v[min(48, slot_k - 3)]
                if got != exp:
                    raise ValueError(f"72-slot pad mismatch at j={j}, s={s}, k={slot_k}")
            if j == 11:
                for r in range(49):
                    if g_num[s][r] > v[r] * g_den[s]:
                        raise ValueError(f"Receipt.last failed at s={s}, r={r}")
            else:
                pay = o_pay[j, s]
                for wt, shift, succ in o_items[j, s]:
                    if wt < 0 or shift > 4:
                        raise ValueError(f"Receipt.wt / shift failed at j={j}, s={s}")
                    for ns, wts in succ:
                        if not supported(Q_CELL, j + 1, ns) or any(w < 0 for w in wts):
                            raise ValueError(f"Receipt.wt failed at j={j}, s={s}, succ={ns}")
                for r in range(49):
                    step_sum = pay + sum(
                        wt
                        * sum(
                            wts[0] * v_page[j + 1, ns][0]
                            + sum(
                                wts[nu + 1] * v_page[j + 1, ns][clamp_lane(r, (nu + 1) - 5 + shift)]
                                for nu in range(20)
                            )
                            for ns, wts in succ
                        )
                        for wt, shift, succ in o_items[j, s]
                    )
                    if step_sum != (
                        pay
                        + sum(
                            wt
                            * sum(
                                wts[0] * v_page[j + 1, ns][0]
                                + sum(
                                    wts[nu + 1] * v_page[j + 1, ns][0 if r == 0 else clamp_lane(r, (nu + shift) - 4)]
                                    for nu in range(20)
                                )
                                for ns, wts in succ
                            )
                            for wt, shift, succ in o_items[j, s]
                        )
                    ):
                        raise ValueError("shift-index equivalence failed")
                    if step_sum + (1 << 68) > (1 << STRIDE):
                        raise ValueError(f"144-bit stepSum bound failed at j={j}, s={s}, r={r}")
                    if step_sum > (1 << 68) * v[r]:
                        raise ValueError(f"Receipt.step failed at j={j}, s={s}, r={r}")

    # 5. Check exact cell outputs F(6, 16), M0(6, 16), and per-cell Q(6, 16).
    rho = product.REFUND
    fee_616 = mean_616 = Fraction(0)
    root_lanes = {}
    for kp in range(1, Q_CELL + 1):
        prob = Fraction(comb(Q_CELL, kp) * ((U_CELL - 1) ** (Q_CELL - kp)), U_CELL ** Q_CELL)
        sc = Fraction(1, (rho ** (Q_CELL - kp)) * (1 << 172))
        root_lanes[kp] = [sc * v_page[0, (kp, 0, 0, 0, 0)][r] for r in range(49)]
        mean_616 += prob * root_lanes[kp][0]
        fee_616 += prob * root_lanes[kp][16]

    q_cell_616 = mean_616 / 2
    for d in range(16):
        lam = Fraction(1, 1 << d)
        cand = sum(
            Fraction(comb(Q_CELL, kp) * ((U_CELL - 1) ** (Q_CELL - kp)), U_CELL ** Q_CELL)
            * root_lanes[kp][16 - d]
            for kp in range(1, Q_CELL + 1)
        ) / (2 - lam)
        if cand < q_cell_616:
            q_cell_616 = cand

    if fee_616 != EXPECTED_F_6_16:
        raise ValueError(f"F(6, 16) mismatch: got {fee_616}")
    if mean_616 != EXPECTED_M0_6_16:
        raise ValueError(f"M0(6, 16) mismatch: got {mean_616}")
    if q_cell_616 != EXPECTED_Q_6_16:
        raise ValueError(f"Q(6, 16) mismatch: got {q_cell_616}")


def _emit_join_chain(slice_names):
    """Build nested right-associated checkRange_join proof term from slice theorem names."""
    if len(slice_names) == 1:
        return slice_names[0]
    head = slice_names[0]
    rest = _emit_join_chain(slice_names[1:])
    return f"(checkRange_join (by decide) (by decide) {head} {rest})"


def _emit_bank_tree(leaf_fn, split_depth, base=0, stride=1):
    """Emit exact nested .bit expression matching NatBank.build / EdgeBank.build."""
    if split_depth == 0:
        return leaf_fn(base, stride)
    left = _emit_bank_tree(leaf_fn, split_depth - 1, base, 2 * stride)
    right = _emit_bank_tree(leaf_fn, split_depth - 1, base + stride, 2 * stride)
    return f"(.bit {left} {right})"


def _emit_congr_tree(leaf_fn, comb_fn, split_depth, base=0, stride=1):
    """Emit direct congruence proof tree without rw/kabstract unfolding."""
    if split_depth == 0:
        return leaf_fn(base, stride)
    left = _emit_congr_tree(leaf_fn, comb_fn, split_depth - 1, base, 2 * stride)
    right = _emit_congr_tree(leaf_fn, comb_fn, split_depth - 1, base + stride, 2 * stride)
    return f"({comb_fn} {left} {right})"


def _emit_gbank_slice_module(lo, hi, label):
    """Emit GBankA (0..15) or GBankB (16..31) importing Defs only."""
    lines = [
        "import Uniform2752FinalPProductCell6_16Defs",
        "",
        "/-!",
        "Statement and proofs; built by the lead before landing.",
        "",
        "Generated by `python3 -B -m generators.CandidateProductCell6_16`.",
        "",
        f"Statement first. Kernel-checked `gBank6_16` slice equalities `gSub_eq_{lo}`..`gSub_eq_{hi - 1}`",
        f"(`{label}` half of the 32 `guardFeeLeaf6` sub-banks) for Product cell `(q, u) = (6, 16)`.",
        "Namespace `Uniform2754.ChainDetailed.Product.Cell6_16`.",
        "Status of pieces: all theorems in this module are pure `NatBank` equalities closed by",
        "`decide +kernel` under `Elab.async false` (status (a), no open inputs).",
        "-/",
        "set_option autoImplicit false",
        "",
        "namespace Uniform2754.ChainDetailed.Product.Cell6_16",
        "",
        "set_option Elab.async false",
        "set_option maxHeartbeats 20000000",
        "set_option maxRecDepth 64000",
        "set_option exponentiation.threshold 100000",
        "",
    ]
    for b in range(lo, hi):
        lines.append(
            f"theorem gSub_eq_{b} : gSub_{b}_6_16 = NatBank.build guardFeeLeaf6 6 {b} 32 := by decide +kernel"
        )
    lines.append("")
    for b in range(lo, hi):
        lines.append(f"#print axioms gSub_eq_{b}")
    lines += [
        "end Uniform2754.ChainDetailed.Product.Cell6_16",
        "",
    ]
    return "\n".join(lines).encode("utf-8")


def _emit_ebank_slice_module(lo, hi, label):
    """Emit one 8-lemma EBank slice module (EBankA1..A4 or EBankB1..B4) importing Defs only."""
    lines = [
        "import Uniform2752FinalPProductCell6_16Defs",
        "",
        "/-!",
        "Statement and proofs; built by the lead before landing.",
        "",
        "Generated by `python3 -B -m generators.CandidateProductCell6_16`.",
        "",
        f"Statement first. Kernel-checked `eBank6_16` slice equalities `eSub_eq_{lo}`..`eSub_eq_{hi - 1}`",
        f"(`{label}` eighth of the 64 `rankGroupLeaf6_16` sub-banks) for Product cell `(q, u) = (6, 16)`.",
        "Namespace `Uniform2754.ChainDetailed.Product.Cell6_16`.",
        "Status of pieces: all theorems in this module are pure `EdgeBank` equalities closed by",
        "`decide +kernel` under `Elab.async false` (status (a), no open inputs).",
        "-/",
        "set_option autoImplicit false",
        "",
        "namespace Uniform2754.ChainDetailed.Product.Cell6_16",
        "",
        "set_option Elab.async false",
        "set_option maxHeartbeats 20000000",
        "set_option maxRecDepth 64000",
        "set_option exponentiation.threshold 100000",
        "",
    ]
    for b in range(lo, hi):
        lines.append(
            f"theorem eSub_eq_{b} : eSub_{b}_6_16 = EdgeBank.build rankGroupLeaf6_16 3 {b} 64 := by decide +kernel"
        )
    lines.append("")
    for b in range(lo, hi):
        lines.append(f"#print axioms eSub_eq_{b}")
    lines += [
        "end Uniform2754.ChainDetailed.Product.Cell6_16",
        "",
    ]
    return "\n".join(lines).encode("utf-8")


def emit_lean_modules_6_16(store):
    """Emit all twelve Lean 4 modules defining Receipt 6 V6_16 O6_16 G6_16 and CellTableC 0 5."""
    radius = store["radius"]
    edge_groups = store["edge_groups"]
    slices_by_j = compute_step_slices(store)
    means, tails = product.guard_laws()
    unit0 = product.unit_cap(745)
    base_1 = (pinned.B_CUT / unit0) * 16 * (2 ** 44) * Fraction(1, Q_CELL * (2 ** 16))

    defs_lines = [
        "import Uniform2752FinalPProductCellTableC",
        "import Uniform2754ChainCompactFields",
        "import Mathlib.Tactic.Eval",
        "",
        "/-!",
        "Statement and proofs; built by the lead before landing.",
        "",
        "Generated by `python3 -B -m generators.CandidateProductCell6_16`.",
        "",
        "Statement first. Definitions, `eval%`-materialized store banks, concrete root-fiber",
        "carriers `(C6_16, ν6_16, Z6_16, hZ_6_16)`, and receipt-parameterized builders",
        "`cellTable6_16OfReceipt` / `cellTable6_16FromReceipt` for Product cell `(q, u) = (6, 16)`",
        "(`k = 0 : Fin 3`, `i = 5 : Fin 28`).",
        "Namespace `Uniform2754.ChainDetailed.Product.Cell6_16`.",
        "Status of pieces:",
        "* definitions and proved carrier properties (status (a)): bank types, exact pure-`Nat`",
        "  offer/guard evaluators, `eval%` sub-banks `gSub_0_6_16..gSub_31_6_16` and",
        "  `eSub_0_6_16..eSub_63_6_16`, block banks `bank0_6_16..bank11_6_16`, `(V6_16, O6_16, G6_16)`,",
        "  concrete root-fiber carrier `(C6_16, ν6_16, Z6_16, hZ_6_16)`, and receipt-parameterized",
        "  `CellTableC 0 5` builders `cellTable6_16OfReceipt` and `cellTable6_16FromReceipt`",
        "  (kernel verification of the banks and `receipt6_16` lives in the companion modules",
        "  `GBankA`, `GBankB`, `EBankA1..A4`, `EBankB1..B4`, and `Data` so each module builds around ~8 GB);",
        "* open inputs (status (c), OPEN): `R : Receipt 6 V6_16 O6_16 G6_16` (discharged in `Data`)",
        "  and `Cst : Reentry.PPage` (plus `hfeeAt`, `M`, `rootCost` at `CellTableC.toData`).",
        "-/",
        "set_option autoImplicit false",
        "",
        "namespace Uniform2754.ChainDetailed.Product.Cell6_16",
        "",
        "-- Synchronous elaboration: release each kernel check's WHNF memory before the next starts.",
        "set_option Elab.async false",
        "",
        "open Finset",
        "open Uniform2754.ChainCompact",
        "open Short2755.Primary.RootGame",
        "open Short2755.Primary.RootGame.Alias29",
        "set_option maxHeartbeats 20000000",
        "set_option maxRecDepth 64000",
        "set_option exponentiation.threshold 100000",
        "",
        "abbrev R144 : ℕ := 2 ^ 144",
        "",
        "/-- Force `Nat` argument to a canonical numeral before passing to `f` for WHNF cache sharing. -/",
        "def canonNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=",
        "  match n with",
        "  | 0 => f 0",
        "  | m + 1 => f (m + 1)",
        "",
        "theorem canonNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : canonNat n f = f n := by",
        "  cases n <;> rfl",
        "",
        "inductive NatBank where",
        "  | zero : ℕ → NatBank",
        "  | bit : NatBank → NatBank → NatBank",
        "deriving DecidableEq, Lean.ToExpr",
        "",
        "def NatBank.get : NatBank → ℕ → ℕ",
        "  | .zero x, _ => x",
        "  | .bit l r, n => if n % 2 = 0 then l.get (n / 2) else r.get (n / 2)",
        "",
        "def NatBank.build (f : ℕ → ℕ) : ℕ → ℕ → ℕ → NatBank",
        "  | 0, base, _ => .zero (f base)",
        "  | d + 1, base, stride =>",
        "      .bit (NatBank.build f d base (2 * stride)) (NatBank.build f d (base + stride) (2 * stride))",
        "",
        "inductive PairBank where",
        "  | zero : ℕ → ℕ → PairBank",
        "  | bit : PairBank → PairBank → PairBank",
        "deriving Lean.ToExpr",
        "",
        "def PairBank.get : PairBank → ℕ → ℕ × ℕ",
        "  | .zero t p, _ => (t, p)",
        "  | .bit l r, n => if n % 2 = 0 then l.get (n / 2) else r.get (n / 2)",
        "",
        "def PairBank.build (f : ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ → PairBank",
        "  | 0, base, _ =>",
        "      let v := f base",
        "      .zero v.1 v.2",
        "  | d + 1, base, stride =>",
        "      .bit (PairBank.build f d base (2 * stride)) (PairBank.build f d (base + stride) (2 * stride))",
        "",
        "structure CompactEdge where",
        "  a : ℕ",
        "  b : ℕ",
        "  totW : ℕ",
        "  flatW : ℕ",
        "  shifts : List (ℕ × ℕ)",
        "deriving DecidableEq, Lean.ToExpr",
        "",
        "inductive EdgeBank where",
        "  | zero : List CompactEdge → EdgeBank",
        "  | bit : EdgeBank → EdgeBank → EdgeBank",
        "deriving DecidableEq, Lean.ToExpr",
        "",
        "def EdgeBank.get : EdgeBank → ℕ → List CompactEdge",
        "  | .zero x, _ => x",
        "  | .bit l r, n => if n % 2 = 0 then l.get (n / 2) else r.get (n / 2)",
        "",
        "def EdgeBank.build (f : ℕ → List CompactEdge) : ℕ → ℕ → ℕ → EdgeBank",
        "  | 0, base, _ => .zero (f base)",
        "  | d + 1, base, stride =>",
        "      .bit (EdgeBank.build f d base (2 * stride)) (EdgeBank.build f d (base + stride) (2 * stride))",
        "",
        "inductive StateBank where",
        "  | zero : Mix.State → StateBank",
        "  | bit : StateBank → StateBank → StateBank",
        "",
        "def StateBank.get : StateBank → ℕ → Mix.State",
        "  | .zero s, _ => s",
        "  | .bit l r, n => if n % 2 = 0 then l.get (n / 2) else r.get (n / 2)",
        "",
        "def StateBank.build (f : ℕ → Mix.State) : ℕ → ℕ → ℕ → StateBank",
        "  | 0, base, _ => .zero (f base)",
        "  | d + 1, base, stride =>",
        "      .bit (StateBank.build f d base (2 * stride)) (StateBank.build f d (base + stride) (2 * stride))",
        "",
        "def ceilDiv (num den : ℕ) : ℕ := (num + den - 1) / den",
        "",
        "/-- All `462` `Mix.State`s with `Mix.count s ≤ 6` in `Mix.rank 6 s` order `0..461`. -/",
        "def genStates6 : List Mix.State :=",
        "  (List.range 7).flatMap fun k =>",
        "    (List.range (7 - k)).flatMap fun x =>",
        "      (List.range (7 - k - x)).flatMap fun y =>",
        "        (List.range (7 - k - x - y)).flatMap fun h =>",
        "          (List.range (7 - k - x - y - h)).map fun w =>",
        "            ⟨k, x, y, h, w⟩",
        "",
        "def stateByRank6 : StateBank :=",
        "  let arr := genStates6",
        "  StateBank.build (fun idx => arr.getD idx ⟨0, 0, 0, 0, 0⟩) 9 0 1",
        "",
        "def supportedB6 (j : ℕ) (s : Mix.State) : Bool :=",
        "  decide (j ≤ 11) && decide (s.k ≤ 6) && decide (Mix.count s ≤ 6) &&",
        "  (if j = 0 then decide (1 ≤ s.k ∧ s.x = 0 ∧ s.y = 0 ∧ s.h = 0 ∧ s.w = 0)",
        "   else if j = 1 then decide (s.h = 0 ∧ s.w = 0)",
        "   else if j = 2 then decide (s.w = 0)",
        "   else if j = 3 ∨ j = 11 then true",
        "   else decide (s.w = 0 ∨ s.w = 6 - s.k - s.x - s.y - s.h))",
        "",
        "/-- 244-bit scalar escape radii `radius[j, k, m]` at `(q, u) = (6, 16)`. -/",
        "def rad6_16 : ℕ → ℕ → ℕ → ℕ",
    ]
    lines = defs_lines
    for (j, k, m), val in sorted(radius.items()):
        if val:
            lines.append(f"  | {j}, {k}, {m} => 0x{val:x}")
    lines.append("  | _, _, _ => 0")

    lines += [
        "",
        "/-- Exact 1,020-target guard first moments `μ_{k, t} = num / den` (`1` outside `k < 4 ∧ t < 4`). -/",
        "def guardMean6 : ℕ → ℕ → ℕ × ℕ",
    ]
    for (k, t), m_frac in sorted(means.items()):
        lines.append(f"  | {k}, {t} => ({m_frac.numerator}, {m_frac.denominator})")
    lines.append("  | _, _ => (1, 1)")

    lines += [
        "",
        "/-- Exact 1,020-target guard hit histograms `(hits, count)` on `{(1,0), (2,0), (1,1)}`. -/",
        "def guardHist6 : ℕ → ℕ → Option (ℕ × List (ℕ × ℕ))",
    ]
    for (k, t) in ((1, 0), (2, 0), (1, 1)):
        hist = tails[k, t]
        tot = hist.total()
        items_str = [f"({x},{cnt})" for x, cnt in sorted(hist.items())]
        lines.append(f"  | {k}, {t} => some ({tot}, [")
        for idx in range(0, len(items_str), 10):
            chunk = ", ".join(items_str[idx : idx + 10])
            suffix = "," if idx + 10 < len(items_str) else "])"
            lines.append(f"      {chunk}{suffix}")
    lines.append("  | _, _ => none")

    lines += [
        "",
        f"def guardBaseNum6 : ℕ := {base_1.numerator}",
        f"def guardBaseDen6 : ℕ := {base_1.denominator}",
        "",
        "def computeGuardFee6 (k t r : ℕ) : ℕ :=",
        "  let m := guardMean6 k t",
        "  if r = 0 ∨ k = 0 then ceilDiv (m.1 <<< 244) m.2",
        "  else",
        "    let thN := k * guardBaseNum6 * (1 <<< r)",
        "    let thD := guardBaseDen6",
        "    match guardHist6 k t with",
        "    | some th =>",
        "        let acc := th.2.foldl (fun s xc =>",
        "          let fs := if xc.1 * thD ≤ 2 * thN * 1020 then xc.1 * xc.1 * thD * thD",
        "                    else (xc.1 * thD - thN * 1020) * 4 * thN * 1020",
        "          s + xc.2 * fs) 0",
        "        ceilDiv (acc <<< 244) (th.1 * 4 * thN * thD * 1040400)",
        "    | none =>",
        "        let f1 := if thD ≤ 2 * thN then thD * thD else (thD - thN) * 4 * thN",
        "        ceilDiv ((m.1 * f1) <<< 244) (m.2 * 4 * thN * thD)",
        "",
        "def guardIdx6 (k t r : ℕ) : ℕ := (k * 5 + t) * 49 + r",
        "",
        "def guardFeeLeaf6 (idx : ℕ) : ℕ :=",
        "  if idx ≥ 1715 then 0 else",
        "  let r := idx % 49",
        "  let kt := idx / 49",
        "  computeGuardFee6 (kt / 5) (kt % 5) r",
        "",
        "def buildGuardFeeBank6 : NatBank := NatBank.build guardFeeLeaf6 11 0 1",
        "",
        "/-- Hex-packed `CompactEdge` rank groups (`a | (b <<< 4) | (mask <<< 8) | (nzWeights <<< 29)`). -/",
        "def rawRankGroup6_16 : ℕ → ℕ → ℕ → ℕ → List ℕ",
    ]
    for (shape, role, k, m), group in sorted(edge_groups.items()):
        packs = encode_group_packs(group)
        if not packs:
            lines.append(f"  | {shape}, {role}, {k}, {m} => []")
        else:
            lines.append(f"  | {shape}, {role}, {k}, {m} => [")
            for idx, pack in enumerate(packs):
                suffix = "," if idx + 1 < len(packs) else "]"
                lines.append(f"      0x{pack:x}{suffix}")
    lines.append("  | _, _, _, _ => []")

    lines += [
        "",
        "def mask60 : ℕ := 0xfffffffffffffff",
        "",
        "def unpackEdgeShifts : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → ℕ × List (ℕ × ℕ)",
        "  | 0, _, _, _, tot, acc => (tot, acc.reverse)",
        "  | fuel + 1, sIdx, mask, rest, tot, acc =>",
        "      if (mask &&& 1) = 1 then",
        "        let w := rest &&& mask60",
        "        unpackEdgeShifts fuel (sIdx + 1) (mask >>> 1) (rest >>> 60) (tot + w) ((sIdx, w) :: acc)",
        "      else",
        "        unpackEdgeShifts fuel (sIdx + 1) (mask >>> 1) rest tot acc",
        "",
        "def unpackCompactEdge (pack : ℕ) : CompactEdge :=",
        "  let a := pack &&& 15",
        "  let b := (pack >>> 4) &&& 15",
        "  let mask := (pack >>> 8) &&& 0x1fffff",
        "  let rest0 := pack >>> 29",
        "  let flatW := if (mask &&& 1) = 1 then rest0 &&& mask60 else 0",
        "  let rest1 := if (mask &&& 1) = 1 then rest0 >>> 60 else rest0",
        "  let ts := unpackEdgeShifts 20 0 (mask >>> 1) rest1 flatW []",
        "  ⟨a, b, ts.1, flatW, ts.2⟩",
        "",
        "def parseRankGroup (ps : List ℕ) : List CompactEdge :=",
        "  ps.map unpackCompactEdge",
        "",
        "def shapeCompactIdx (sh : ℕ) : ℕ :=",
        "  if sh = 0 then 0 else if sh = 1 then 1 else if sh = 4 then 2 else 3",
        "",
        "def shapeFromCompactIdx (si : ℕ) : ℕ :=",
        "  if si = 0 then 0 else if si = 1 then 1 else if si = 2 then 4 else 5",
        "",
        "def groupIdx6 (sh role k m : ℕ) : ℕ := ((shapeCompactIdx sh * 3 + role) * 7 + k) * 5 + m",
        "",
        "def rankGroupLeaf6_16 (idx : ℕ) : List CompactEdge :=",
        "  if idx ≥ 420 then [] else",
        "  let m := idx % 5",
        "  let q1 := idx / 5",
        "  let k := q1 % 7",
        "  let q2 := q1 / 7",
        "  let role := q2 % 3",
        "  let sh := shapeFromCompactIdx (q2 / 3)",
        "  parseRankGroup (rawRankGroup6_16 sh role k m)",
        "",
        "def buildRankGroupBank6_16 : EdgeBank := EdgeBank.build rankGroupLeaf6_16 9 0 1",
        "",
        "def shapeOf6_16 (j : ℕ) : ℕ :=",
        "  if j = 0 then 0 else if j = 1 then 1 else if j ≤ 7 then 4 else 5",
        "",
        "def alpha6_16 (j : ℕ) : ℕ × ℕ :=",
        "  if j = 0 then (0, 1)",
        "  else if j ≤ 2 then (16, 15)",
        "  else if j = 3 then (31, 30)",
        "  else if j = 4 then (481, 480)",
        "  else (1, 1)",
        "",
        "def polyStep (a b : ℕ) (p : List ℕ) : List ℕ :=",
        "  let left := (p ++ [0]).map (a * ·)",
        "  let right := (0 :: p).map (b * ·)",
        "  List.zipWith (· + ·) left right",
        "",
        "def polyPow (r a b : ℕ) : List ℕ → List ℕ :=",
        "  Nat.rec id (fun _ ih p => polyStep a b (ih p)) r",
        "",
        "def selectionNum6_16 (j n w : ℕ) : List ℕ × ℕ :=",
        "  let ad := alpha6_16 j",
        "  (polyPow (n - w) ad.2 ad.1 (polyPow w 1 2 [1]), ad.2 ^ (n - w))",
        "",
        "def quota6_16 : ℕ → List (ℕ × ℕ × ℕ)",
    ]
    for seen in range(Q_CELL + 1):
        q_wts = product.quota(Q_CELL, U_CELL, seen)
        q_entries = ", ".join(
            f"({sh},{w.numerator},{w.denominator})" for sh, w in enumerate(q_wts) if w
        )
        lines.append(f"  | {seen} => [{q_entries}]")
    lines.append("  | _ => [(0, 1, 1)]")

    lines += [
        "",
        "abbrev RawTerm := ℕ × ℕ × ℕ × ℕ × ℕ",
        "",
        "def rawOffers6_16 (j : ℕ) (s : Mix.State) : ℕ × List RawTerm :=",
        "  let n := 6 - s.k - s.x - s.y - s.h",
        "  let selP := selectionNum6_16 j n s.w",
        "  let sel := selP.1",
        "  let selDen := selP.2",
        "  let ad := alpha6_16 j",
        "  let aNum := ad.1",
        "  let aDen := ad.2",
        "  let prec := 40 + 12 * (10 - j) + 80",
        "  let init : ℕ × ℕ × List RawTerm := (0, 0, [])",
        "  let res := sel.foldl (fun (st : ℕ × ℕ × List RawTerm) z =>",
        "    let t := st.1",
        "    let dropAcc := st.2.1",
        "    let acc := st.2.2",
        "    if z = 0 then (t + 1, dropAcc, acc)",
        "    else",
        "      let inner := (List.range (s.h + 1)).foldl (fun (da : ℕ × List RawTerm) l =>",
        "        let m := t + l",
        "        let rem := s.h - l",
        "        if s.k + m > 8 ∨ m > 4 ∨ 6 - n + t > 9 then",
        "          let termDrop := z * Nat.choose s.h l * 4 ^ l * 111 ^ rem *",
        "            100 ^ (s.h - rem) * rad6_16 j s.k m",
        "          (da.1 + termDrop, da.2)",
        "        else",
        "          let raw : List (ℕ × ℕ × ℕ) :=",
        "            if t = 1 ∧ l = 0 then",
        "              [(0, (n - s.w) * aNum * 40, aDen * 39), (1, s.w * aNum * 40, aDen * 39)]",
        "            else",
        "              let mult := if l ≥ 2 then 4 ^ l else 1",
        "              [(if l = 1 then 2 else 0, z * Nat.choose s.h l * 40 ^ m * mult, selDen * 39 ^ m)]",
        "          let maxW := 6 - s.k - s.x - s.y - m",
        "          let chord : List (ℕ × ℕ × ℕ) :=",
        "            if 3 ≤ j ∧ j ≤ 9 ∧ 0 < rem ∧ rem < maxW then",
        "              [(0, maxW - rem, maxW), (maxW, rem, maxW)]",
        "            else [(rem, 1, 1)]",
        "          let mix : List (ℕ × ℕ × ℕ) :=",
        "            if j = 3 then quota6_16 (min 6 (6 - n + s.w + t)) else [(0, 1, 1)]",
        "          let tA' := raw.foldl (fun a1 rw =>",
        "            if rw.2.1 = 0 then a1 else",
        "            chord.foldl (fun a2 ch =>",
        "              if ch.2.1 = 0 then a2 else",
        "              mix.foldl (fun a3 mx =>",
        "                if mx.2.1 = 0 then a3 else",
        "                let wt := ceilDiv ((rw.2.1 * ch.2.1 * mx.2.1) <<< 20) (rw.2.2 * ch.2.2 * mx.2.2)",
        "                (m, rw.1, ch.1, mx.1, wt) :: a3) a2) a1) da.2",
        "          (da.1, tA')) (dropAcc, acc)",
        "      (t + 1, inner.1, inner.2)) init",
        "  let payNum := res.2.1 * 40 ^ n * 111 ^ (2 * (s.x + s.y))",
        "  let payDen := selDen * 100 ^ s.h * 39 ^ n * 100 ^ (2 * (s.x + s.y)) * 2 ^ (244 - prec)",
        "  (ceilDiv payNum payDen, res.2.2.reverse)",
        "",
        "def arrivals6 (h w free : ℕ) : List ℕ :=",
        "  let rates := List.replicate h 1920 ++ List.replicate w 480 ++ List.replicate free 240",
        "  rates.foldl (fun row p =>",
        "    match row with",
        "    | [r0, r1, r2, r3, r4] =>",
        "        let q := 79872 - p",
        "        [q * r0, p * r0 + q * r1, p * r1 + q * r2, p * r2 + q * r3, p * r3 + 79872 * r4]",
        "    | _ => row) [1, 0, 0, 0, 0]",
        "",
        "def guardNum6With (gBank : NatBank) (s : Mix.State) (r : ℕ) : ℕ :=",
        "  let n := 6 - s.k - s.x - s.y - s.h",
        "  let dist := arrivals6 s.h s.w (n - s.w)",
        "  (List.zipWith (· * ·) dist ((List.range 5).map fun t => gBank.get (guardIdx6 s.k t r))).sum",
        "",
        "def guardDen6 (s : Mix.State) : ℕ :=",
        "  let n := 6 - s.k - s.x - s.y - s.h",
        "  (1 <<< 204) * 79872 ^ (n + s.h)",
        "",
        "-- Algebraic 144-bit SIMD panel masks (`48` positive lanes `1..48`, `72` padded slots `0..71`).",
        "def rep144 (n : ℕ) : ℕ := (R144 ^ n - 1) / (R144 - 1)",
        "def panelOnes : ℕ := rep144 48",
        "def panelMask : ℕ := 2 ^ (144 * 48) - 1",
        "def outPanelMask : ℕ := ((1 <<< 76) - 1) * panelOnes",
        "def padLoOnes : ℕ := rep144 4",
        "def padHiOnes : ℕ := rep144 20",
        "def round68 : ℕ := ((1 <<< 68) - 1) * panelOnes",
        "",
        "def padPanel (pLo pHi top panel : ℕ) : ℕ :=",
        "  let hi := fieldAt 144 panel 47",
        "  (panel <<< (144 * 4)) + pLo * top + ((pHi * hi) <<< (144 * 52))",
        "",
        "def buildGuardBank6 (sBank : StateBank) (gBank : NatBank) (pLo pHi : ℕ) : PairBank :=",
        "  PairBank.build (fun idx =>",
        "    if idx ≥ 462 then (0, 0) else",
        "    let s := sBank.get idx",
        "    if !supportedB6 11 s then (0, 0) else",
        "    let den := guardDen6 s",
        "    let top := ceilDiv (guardNum6With gBank s 0) den",
        "    let panel := (List.range 48).foldl (fun acc i =>",
        "      acc + (ceilDiv (guardNum6With gBank s (i + 1)) den <<< (144 * i))) 0",
        "    (top, padPanel pLo pHi top panel)) 9 0 1",
        "",
        "def shiftsAcc (nTop nPad pMask shift : ℕ) : List (ℕ × ℕ) → ℕ × ℕ",
        "  | [] => (0, 0)",
        "  | p :: rest =>",
        "      let r := shiftsAcc nTop nPad pMask shift rest",
        "      (p.2 * nTop + r.1, p.2 * ((nPad >>> (144 * (p.1 + shift))) &&& pMask) + r.2)",
        "",
        "def nextStateKXY (k x y m older : ℕ) (e : CompactEdge) : Mix.State :=",
        "  ⟨k + m - e.a - e.b, y + e.b, e.a, x, older⟩",
        "",
        "def nextState6 (s : Mix.State) (m older : ℕ) (e : CompactEdge) : Mix.State :=",
        "  nextStateKXY s.k s.x s.y m older e",
        "",
        "def edgesAcc (nextBank : PairBank) (pOnes pMask : ℕ)",
        "    (k x y m older shift : ℕ) : List CompactEdge → ℕ × ℕ",
        "  | [] => (0, 0)",
        "  | e :: rest =>",
        "      let ns := nextStateKXY k x y m older e",
        "      let r := edgesAcc nextBank pOnes pMask k x y m older shift rest",
        "      canonNat (Mix.rank 6 ns) fun rnk =>",
        "        let np := nextBank.get rnk",
        "        let sh := shiftsAcc np.1 np.2 pMask shift e.shifts",
        "        ((e.flatW * np.1 + sh.1) + r.1, (e.flatW * np.1 * pOnes + sh.2) + r.2)",
        "",
        "def termsAcc (eBank : EdgeBank) (nextBank : PairBank)",
        "    (pOnes pMask sh : ℕ) (s : Mix.State) : List RawTerm → ℕ × ℕ",
        "  | [] => (0, 0)",
        "  | tm :: rest =>",
        "      let r := termsAcc eBank nextBank pOnes pMask sh s rest",
        "      canonNat tm.1 fun m =>",
        "      canonNat tm.2.1 fun role =>",
        "      canonNat tm.2.2.1 fun older =>",
        "      canonNat tm.2.2.2.1 fun shift =>",
        "      canonNat (groupIdx6 sh role s.k m) fun gIdx =>",
        "        let c := edgesAcc nextBank pOnes pMask s.k s.x s.y m older shift (eBank.get gIdx)",
        "        (tm.2.2.2.2 * c.1 + r.1, tm.2.2.2.2 * c.2 + r.2)",
        "",
        "def stepAcc6_16 (eBank : EdgeBank) (pOnes pMask : ℕ)",
        "    (j : ℕ) (nextBank : PairBank) (s : Mix.State) : ℕ × ℕ :=",
        "  let sh := shapeOf6_16 j",
        "  let ro := rawOffers6_16 j s",
        "  let t := termsAcc eBank nextBank pOnes pMask sh s ro.2",
        "  (ro.1 + t.1, ro.1 * pOnes + t.2)",
        "",
        "def buildStepBank6 (sBank : StateBank) (eBank : EdgeBank)",
        "    (pOnes pMask outMask rnd68 pLo pHi : ℕ) (j : ℕ) (nextBank : PairBank) : PairBank :=",
        "  PairBank.build (fun idx =>",
        "    if idx ≥ 462 then (0, 0) else",
        "    let s := sBank.get idx",
        "    if !supportedB6 j s then (0, 0) else",
        "    let ap := stepAcc6_16 eBank pOnes pMask j nextBank s",
        "    let outTop := (ap.1 + (1 <<< 68) - 1) >>> 68",
        "    let outPanel := ((ap.2 + rnd68) >>> 68) &&& outMask",
        "    (outTop, padPanel pLo pHi outTop outPanel)) 9 0 1",
        "",
        "/-! ### Per-Block and Per-SubBank `eval%` Materialization (Untrusted; Verified Slice-by-Slice Below) -/",
    ]

    for b in range(32):
        lines += [
            "",
            "set_option maxHeartbeats 0 in",
            "set_option maxRecDepth 1000000 in",
            f"def gSub_{b}_6_16 : NatBank := eval% NatBank.build guardFeeLeaf6 6 {b} 32",
        ]
    g_tree_expr = _emit_bank_tree(lambda b, _s: f"gSub_{b}_6_16", 5)
    lines += [
        "",
        f"def gBank6_16 : NatBank := {g_tree_expr}",
    ]

    for b in range(64):
        lines += [
            "",
            "set_option maxHeartbeats 0 in",
            "set_option maxRecDepth 1000000 in",
            f"def eSub_{b}_6_16 : EdgeBank := eval% EdgeBank.build rankGroupLeaf6_16 3 {b} 64",
        ]
    e_tree_expr = _emit_bank_tree(lambda b, _s: f"eSub_{b}_6_16", 6)
    lines += [
        "",
        f"def eBank6_16 : EdgeBank := {e_tree_expr}",
        "",
        "set_option maxHeartbeats 0 in",
        "set_option maxRecDepth 1000000 in",
        "def bank11_6_16 : PairBank := eval% buildGuardBank6 stateByRank6 gBank6_16 padLoOnes padHiOnes",
    ]

    for j in range(10, -1, -1):
        lines += [
            "",
            "set_option maxHeartbeats 0 in",
            "set_option maxRecDepth 1000000 in",
            f"def bank{j}_6_16 : PairBank := eval%",
            f"  buildStepBank6 stateByRank6 eBank6_16 panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes {j} bank{j + 1}_6_16",
        ]

    lines += [
        "",
        "def bankAt6_16 : ℕ → PairBank",
        "  | 0 => bank0_6_16 | 1 => bank1_6_16 | 2 => bank2_6_16 | 3 => bank3_6_16",
        "  | 4 => bank4_6_16 | 5 => bank5_6_16 | 6 => bank6_6_16 | 7 => bank7_6_16",
        "  | 8 => bank8_6_16 | 9 => bank9_6_16 | 10 => bank10_6_16 | _ => bank11_6_16",
        "",
        "def pairLane (tp : ℕ × ℕ) (r : ℕ) : ℕ :=",
        "  if r = 0 then tp.1 else fieldAt 144 tp.2 (r + 3)",
        "",
        "def readBankLane (b : PairBank) (s : Mix.State) (r : ℕ) : ℕ :=",
        "  pairLane (b.get (Mix.rank 6 s)) r",
        "",
        "def vNat6_16 (j : ℕ) (s : Mix.State) (r : ℕ) : ℕ :=",
        "  if decide (j ≤ 11) && supportedB6 j s && decide (r ≤ 48) then",
        "    readBankLane (bankAt6_16 j) s r",
        "  else 0",
        "",
        "/-! ### Checker Predicates, Symbolic Store Definitions, and Root-Fiber Carriers -/",
        "",
        "def checkRankInv6 : Bool :=",
        "  genStates6.all fun s =>",
        "    let r := Mix.rank 6 s",
        "    decide (r < 462) && decide (stateByRank6.get r = s)",
        "",
        "def checkRange (lo hi : ℕ) (p : ℕ → Bool) : Bool :=",
        "  (List.range (hi - lo)).all fun d => p (lo + d)",
        "",
        "theorem checkRange_join {a b c : ℕ} {p : ℕ → Bool} (hab : a ≤ b) (hbc : b ≤ c)",
        "    (h1 : checkRange a b p = true) (h2 : checkRange b c p = true) :",
        "    checkRange a c p = true := by",
        "  simp only [checkRange, List.all_eq_true, List.mem_range] at h1 h2 ⊢",
        "  intro d hd",
        "  by_cases hlt : a + d < b",
        "  · exact h1 d (by omega)",
        "  · have h2' := h2 (a + d - b) (by omega)",
        "    rwa [show b + (a + d - b) = a + d by omega] at h2'",
        "",
        "theorem checkRange_zero {n : ℕ} {p : ℕ → Bool} (h : checkRange 0 n p = true)",
        "    {r : ℕ} (hr : r < n) : p r = true := by",
        "  unfold checkRange at h",
        "  rw [List.all_eq_true] at h",
        "  have hr' : r ∈ List.range (n - 0) := List.mem_range.mpr (by omega)",
        "  simpa only [Nat.zero_add] using h r hr'",
        "",
        "def checkWellFormedAt (j : ℕ) (b : PairBank) (rnk : ℕ) : Bool :=",
        "  let s := stateByRank6.get rnk",
        "  if supportedB6 j s then",
        "    let tp := b.get rnk",
        "    decide (tp.1 < R144) &&",
        "    (List.range 48).all (fun i =>",
        "      decide (pairLane tp (i + 1) ≤ pairLane tp i)) &&",
        "    (List.range 72).all (fun k =>",
        "      decide (fieldAt 144 tp.2 k =",
        "        pairLane tp (if k < 4 then 0 else min 48 (k - 3))))",
        "  else true",
        "",
        "def checkStepAt (eBank : EdgeBank) (pOnes pMask : ℕ)",
        "    (j : ℕ) (cur next : PairBank) (rnk : ℕ) : Bool :=",
        "  let s := stateByRank6.get rnk",
        "  if supportedB6 j s then",
        "    let sh := shapeOf6_16 j",
        "    let ro := rawOffers6_16 j s",
        "    let wtOk := ro.2.all fun tm =>",
        "      decide (tm.2.2.2.1 ≤ 4) &&",
        "      (eBank.get (groupIdx6 sh tm.2.1 s.k tm.1)).all fun e =>",
        "        supportedB6 (j + 1) (nextState6 s tm.1 tm.2.2.1 e) &&",
        "        e.shifts.all fun p => decide (p.1 < 20)",
        "    let ap := stepAcc6_16 eBank pOnes pMask j next s",
        "    let tp := cur.get rnk",
        "    wtOk && decide (ap.1 < R144) &&",
        "    decide (ap.1 ≤ 2 ^ 68 * pairLane tp 0) &&",
        "    (List.range 48).all fun i =>",
        "      decide (fieldAt 144 ap.2 i ≤ 2 ^ 68 * pairLane tp (i + 1))",
        "  else true",
        "",
        "def checkGuardAt (gBank : NatBank) (b11 : PairBank) (rnk : ℕ) : Bool :=",
        "  let s := stateByRank6.get rnk",
        "  if supportedB6 11 s then",
        "    let den := guardDen6 s",
        "    let tp := b11.get rnk",
        "    (List.range 49).all fun r =>",
        "      decide (guardNum6With gBank s r ≤ pairLane tp r * den)",
        "  else true",
        "",
        "theorem card_le_fin6 (j : Fin 6) :",
        "    (@Finset.filter (Fin 6) (fun h => h.val ≤ j.val)",
        "      (fun h => Nat.decLe h.val j.val) Finset.univ).card = j.val + 1 := by",
        "  fin_cases j <;> decide",
        "",
        "open scoped Classical",
        "noncomputable section",
        "",
        "def edgeShiftSum : List (ℕ × ℕ) → ℕ → ℕ",
        "  | [], _ => 0",
        "  | p :: rest, ν => (if p.1 = ν then p.2 else 0) + edgeShiftSum rest ν",
        "",
        "def edgeVec (e : CompactEdge) : ℕ → ℚ",
        "  | 0 => (e.flatW : ℚ)",
        "  | ν + 1 => (edgeShiftSum e.shifts ν : ℚ)",
        "",
        "theorem edgeVec_nonneg (e : CompactEdge) (ν : ℕ) : 0 ≤ edgeVec e ν := by",
        "  cases ν <;> exact Nat.cast_nonneg _",
        "",
        "def rankGroup6_16 (sh role k m : ℕ) : List CompactEdge :=",
        "  eBank6_16.get (groupIdx6 sh role k m)",
        "",
        "def mkItem6_16 (sh : ℕ) (s : Mix.State) (tm : RawTerm) : Item where",
        "  wt := (tm.2.2.2.2 : ℚ)",
        "  shift := tm.2.2.2.1",
        "  succ := (rankGroup6_16 sh tm.2.1 s.k tm.1).map fun e =>",
        "    (nextState6 s tm.1 tm.2.2.1 e, edgeVec e)",
        "",
        "/-- `Offers` instance for Product cell `(6, 16)`. -/",
        "def O6_16 : Offers where",
        "  payment j s := ((rawOffers6_16 j s).1 : ℚ)",
        "  items j s := (rawOffers6_16 j s).2.map (mkItem6_16 (shapeOf6_16 j) s)",
        "",
        "def guardNum6 (s : Mix.State) (r : ℕ) : ℕ := guardNum6With gBank6_16 s r",
        "",
        "/-- Guard table `G6_16` for Product cell `(6, 16)`. -/",
        "def G6_16 (s : Mix.State) (r : ℕ) : ℚ := (guardNum6 s r : ℚ) / (guardDen6 s : ℚ)",
        "",
        "/-- `Page` instance `V6_16` for Product cell `(6, 16)`. -/",
        "def V6_16 : ChainDetailed.Page := fun j s r => (vNat6_16 j s r : ℚ)",
        "",
        "theorem supportedB6_iff (j : ℕ) (s : Mix.State) :",
        "    supportedB6 j s = true ↔ Supported 6 j s := by",
        "  unfold supportedB6 Supported",
        "  have h8 : min 6 8 = 6 := by decide",
        "  have h9 : min 6 9 = 6 := by decide",
        "  rw [h8, h9]",
        "  by_cases h0 : j = 0",
        "  · simp [h0, and_assoc]",
        "  · by_cases h1 : j = 1",
        "    · simp [h0, h1, and_assoc]",
        "    · by_cases h2 : j = 2",
        "      · simp [h0, h1, h2, and_assoc]",
        "      · by_cases h3 : j = 3 ∨ j = 11",
        "        · simp [h0, h1, h2, h3, and_assoc]",
        "        · simp [h0, h1, h2, h3, and_assoc]",
        "",
        "/-- Root weights `w_j = 16 * p_{6, 16}(j + 1)` for `(6, 16)` (`k = 0, i = 5`). -/",
        "def w6_16 (j : Fin 6) : ℚ :=",
        "  (16 : ℚ) * ((Nat.choose 6 (j.val + 1) : ℚ) * (15 : ℚ) ^ (6 - (j.val + 1)) / (16 : ℚ) ^ 6)",
        "",
        "def rs6_16 (j : Fin 6) : Mix.State := ⟨j.val + 1, 0, 0, 0, 0⟩",
        "",
        "def sc6_16 (j : Fin 6) : ℚ :=",
        "  1 / ((16 : ℚ) * rho ^ (6 - (j.val + 1)) * (2 : ℚ) ^ 172)",
        "",
        "def L6_16 (j : Fin 6) (r : ℕ) : ℚ := sc6_16 j * V6_16 0 (rs6_16 j) r",
        "",
        "theorem hw0_6_16 : ∀ j : Fin 6, 0 ≤ w6_16 j := by",
        "  intro j; unfold w6_16; positivity",
        "",
        "theorem hsc_6_16 : ∀ j : Fin 6, True → 0 ≤ sc6_16 j := by",
        "  intro j _; unfold sc6_16 rho; positivity",
        "",
        "theorem hroot_6_16 : ∀ j : Fin 6, True → Supported 6 0 (rs6_16 j) := by",
        "  intro j _",
        "  rw [← supportedB6_iff]",
        "  fin_cases j <;> decide +kernel",
        "",
        "set_option linter.constructorNameAsVariable false",
        "",
        "/-- Concrete root-fiber sample space for Product cell `(6, 16)` (`k = 0, i = 5`). -/",
        "abbrev C6_16 : Type := Option (Fin (Event.width 0) × Batch.Bucket 6)",
        "",
        "def ticket0_6_16 : _root_.Alias29.Digest.Ticket :=",
        "  ((⟨0, by decide⟩, ⟨0, by decide⟩), ⟨0, by decide⟩)",
        "",
        "def ticket1_6_16 : _root_.Alias29.Digest.Ticket :=",
        "  ((⟨1, by decide⟩, ⟨0, by decide⟩), ⟨0, by decide⟩)",
        "",
        "def site0_6_16 : Fin (Event.width 0) :=",
        "  ⟨0, by unfold Event.width; decide⟩",
        "",
        "def witnessBucket6_16 (j : Fin 6) (h : Fin 6) : _root_.Alias29.Digest.Ticket :=",
        "  if h.val ≤ j.val then ticket0_6_16 else ticket1_6_16",
        "",
        "def rootHits6_16 (s₀ : Fin (Event.width 0)) (a : Batch.Bucket 6) : ℕ :=",
        "  (univ.filter (fun h : Fin 6 => Event.owner 0 (a h) = s₀)).card",
        "",
        "private theorem mem_filter_univ_aux {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]",
        "    (x : α) : x ∈ Finset.univ.filter P ↔ P x :=",
        "  ⟨fun h => (Finset.mem_filter.mp h).2,",
        "    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩⟩",
        "",
        "private theorem mem_filter_univ {α : Type} {instFT : Fintype α}",
        "    {P : α → Prop} {instDec : DecidablePred P} (x : α) :",
        "    x ∈ @Finset.filter α P instDec (@Finset.univ α instFT) ↔ P x :=",
        "  @mem_filter_univ_aux α instFT P instDec x",
        "",
        "def fiberSet6_16 (j : Fin 6) : Finset (Fin (Event.width 0) × Batch.Bucket 6) :=",
        "  univ.filter (fun p => rootHits6_16 p.1 p.2 = j.val + 1)",
        "",
        "theorem mem_fiberSet6_16 (j : Fin 6) (p : Fin (Event.width 0) × Batch.Bucket 6) :",
        "    p ∈ fiberSet6_16 j ↔ rootHits6_16 p.1 p.2 = j.val + 1 :=",
        "  mem_filter_univ p",
        "",
        "theorem sum_fiberSet6_16_const (j : Fin 6) (c : ℚ) :",
        "    (∑ p : Fin (Event.width 0) × Batch.Bucket 6,",
        "      if rootHits6_16 p.1 p.2 = j.val + 1 then c else 0) =",
        "      ((fiberSet6_16 j).card : ℚ) * c := by",
        "  have h1 : (∑ p : Fin (Event.width 0) × Batch.Bucket 6,",
        "      if rootHits6_16 p.1 p.2 = j.val + 1 then c else 0) =",
        "      ∑ p ∈ fiberSet6_16 j, c := by",
        "    unfold fiberSet6_16",
        "    exact (Finset.sum_filter (s := Finset.univ)",
        "      (p := fun p : Fin (Event.width 0) × Batch.Bucket 6 => rootHits6_16 p.1 p.2 = j.val + 1)",
        "      (f := fun _ => c)).symm",
        "  exact h1.trans ((Finset.sum_const c).trans (nsmul_eq_mul _ _))",
        "",
        "attribute [local irreducible] fiberSet6_16",
        "",
        "theorem rootHits6_16_witness (j : Fin 6) :",
        "    rootHits6_16 site0_6_16 (witnessBucket6_16 j) = j.val + 1 := by",
        "  have h0 : Event.owner 0 ticket0_6_16 = site0_6_16 := by",
        "    apply Fin.ext",
        "    simp only [Event.owner, Event.width, ticket0_6_16, site0_6_16, Fin.val_zero]",
        "    norm_num",
        "  have h1 : Event.owner 0 ticket1_6_16 ≠ site0_6_16 := by",
        "    intro e",
        "    have hv := congrArg Fin.val e",
        "    simp only [Event.owner, Event.width, ticket1_6_16, site0_6_16, Fin.val_zero] at hv",
        "    norm_num at hv",
        "  have hiff : ∀ h : Fin 6,",
        "      Event.owner 0 (witnessBucket6_16 j h) = site0_6_16 ↔ h.val ≤ j.val := by",
        "    intro h",
        "    unfold witnessBucket6_16",
        "    by_cases hh : h.val ≤ j.val",
        "    · rw [if_pos hh]",
        "      exact ⟨fun _ => hh, fun _ => h0⟩",
        "    · rw [if_neg hh]",
        "      exact ⟨fun he => (h1 he).elim, fun hle => (hh hle).elim⟩",
        "  have hfilt :",
        "      univ.filter (fun h : Fin 6 => Event.owner 0 (witnessBucket6_16 j h) = site0_6_16) =",
        "      @Finset.filter (Fin 6) (fun h => h.val ≤ j.val)",
        "        (fun h => Nat.decLe h.val j.val) Finset.univ := by",
        "    ext h",
        "    simp only [mem_filter, mem_univ, true_and]",
        "    exact hiff h",
        "  unfold rootHits6_16",
        "  rw [hfilt]",
        "  exact card_le_fin6 j",
        "",
        "theorem fiberSet6_16_nonempty (j : Fin 6) : (fiberSet6_16 j).Nonempty :=",
        "  ⟨(site0_6_16, witnessBucket6_16 j), (mem_fiberSet6_16 j _).2 (rootHits6_16_witness j)⟩",
        "",
        "noncomputable def nuWt6_16 (j : Fin 6) : C6_16 → ℚ",
        "  | none => (6 - ((j.val + 1 : ℕ) : ℚ)) / 6",
        "  | some p =>",
        "      if rootHits6_16 p.1 p.2 = j.val + 1 then",
        "        (((j.val + 1 : ℕ) : ℚ) / 6) / ((fiberSet6_16 j).card : ℚ)",
        "      else 0",
        "",
        "theorem nuWt6_16_nonneg (j : Fin 6) (c : C6_16) : 0 ≤ nuWt6_16 j c := by",
        "  cases c with",
        "  | none =>",
        "      change 0 ≤ (6 - ((j.val + 1 : ℕ) : ℚ)) / 6",
        "      have hj : ((j.val + 1 : ℕ) : ℚ) ≤ 6 := by",
        "        exact_mod_cast Nat.succ_le_of_lt j.isLt",
        "      linarith",
        "  | some p =>",
        "      change 0 ≤ if rootHits6_16 p.1 p.2 = j.val + 1 then",
        "        (((j.val + 1 : ℕ) : ℚ) / 6) / ((fiberSet6_16 j).card : ℚ) else 0",
        "      split_ifs <;> positivity",
        "",
        "theorem nuWt6_16_unit (j : Fin 6) : ∑ c : C6_16, nuWt6_16 j c = 1 := by",
        "  let w : ℚ := (((j.val + 1 : ℕ) : ℚ) / 6) / ((fiberSet6_16 j).card : ℚ)",
        "  have hopt : (∑ c : C6_16, nuWt6_16 j c) =",
        "      (6 - ((j.val + 1 : ℕ) : ℚ)) / 6 + ((fiberSet6_16 j).card : ℚ) * w :=",
        "    (Fintype.sum_option (nuWt6_16 j)).trans",
        "      (congrArg ((nuWt6_16 j none) + ·) (sum_fiberSet6_16_const j w))",
        "  have hpos : (0 : ℚ) < ((fiberSet6_16 j).card : ℚ) :=",
        "    Nat.cast_pos.mpr (card_pos.mpr (fiberSet6_16_nonempty j))",
        "  have hne : ((fiberSet6_16 j).card : ℚ) ≠ 0 := hpos.ne'",
        "  rw [hopt]",
        "  dsimp only [w]",
        "  field_simp [hne]",
        "  ring",
        "",
        "/-- Concrete conditional root-share law `ν_j` on `C6_16` for Product cell `(6, 16)`. -/",
        "def ν6_16 (j : Fin 6) : Short2755.Primary.RateAudit.Law C6_16 where",
        "  wt := nuWt6_16 j",
        "  pos := nuWt6_16_nonneg j",
        "  unit := nuWt6_16_unit j",
        "",
        "def siteOrdMass6_16 (s₀ : Fin (Event.width 0)) (a : Batch.Bucket 6) : ℚ :=",
        "  (Load.unitCap 0 / (Fintype.card (Reentry.Core 0) : ℚ)) *",
        "    ∑ z ∈ univ.filter (fun z : Reentry.Core 0 => z.1 = s₀), Reentry.atCore 0 a z",
        "",
        "/-- Concrete scaled site ordinary score `Z_j` on `C6_16` for Product cell `(6, 16)`. -/",
        "def Z6_16 (j : Fin 6) : C6_16 → ℚ",
        "  | none => 0",
        "  | some p => (6 / ((j.val + 1 : ℕ) : ℚ)) * siteOrdMass6_16 p.1 p.2",
        "",
        "theorem atCore0_nonneg (a : Batch.Bucket 6) (z : Reentry.Core 0) :",
        "    0 ≤ Reentry.atCore 0 a z := by",
        "  unfold Reentry.atCore Reentry.observed",
        "  exact mul_nonneg (Lanes.massPos _) ((Reentry.guardData _).obs _ _)",
        "",
        "theorem hZ_6_16 : ∀ j : Fin 6, ∀ c : C6_16, 0 ≤ Z6_16 j c := by",
        "  intro j c",
        "  cases c with",
        "  | none => exact le_rfl",
        "  | some p =>",
        "      unfold Z6_16 siteOrdMass6_16",
        "      refine mul_nonneg (by positivity) (mul_nonneg ?_ ?_)",
        "      · exact div_nonneg (Load.capPos 0) (Nat.cast_nonneg _)",
        "      · exact sum_nonneg fun z _ => atCore0_nonneg p.2 z",
        "",
        "/-- Receipt-parameterized generic `Reentry.CellTableC 0 5` builder for `(6, 16)`. -/",
        "def cellTable6_16OfReceipt (R : Receipt 6 V6_16 O6_16 G6_16) {C : Type} [Fintype C]",
        "    (ν : Fin 6 → Short2755.Primary.RateAudit.Law C)",
        "    (Z : Fin 6 → C → ℚ) (hZ : ∀ j c, 0 ≤ Z j c)",
        "    (Cst : Reentry.PPage) : Reentry.CellTableC 0 5 where",
        "  ι := Fin 6",
        "  C := C",
        "  finι := inferInstance",
        "  finC := inferInstance",
        "  w := w6_16",
        "  ν := ν",
        "  Z := Z",
        "  L := L6_16",
        "  a := 1",
        "  b := 0",
        "  t16 := Moment.width",
        "  hw0 := hw0_6_16",
        "  hZ := hZ",
        "  ha := by norm_num",
        "  hb := by norm_num",
        "  hab := by norm_num",
        "  ht := by unfold Moment.width; norm_num",
        "  hwid := by ring",
        "  q := 6",
        "  V := V6_16",
        "  Cst := Cst",
        "  O := O6_16",
        "  G := G6_16",
        "  R := R",
        "  st := fun _ => True",
        "  rs := rs6_16",
        "  sc := sc6_16",
        "  hroot := hroot_6_16",
        "  hsc := hsc_6_16",
        "  hL := fun _ _ _ => rfl",
        "  scalarLane := fun _ h => (h trivial).elim",
        "",
        "/-- Receipt-parameterized concrete `Reentry.CellTableC 0 5` builder on `(C6_16, ν6_16, Z6_16)`. -/",
        "def cellTable6_16FromReceipt (R : Receipt 6 V6_16 O6_16 G6_16)",
        "    (Cst : Reentry.PPage) : Reentry.CellTableC 0 5 :=",
        "  cellTable6_16OfReceipt R ν6_16 Z6_16 hZ_6_16 Cst",
        "",
        "#print axioms rootHits6_16_witness",
        "#print axioms ν6_16",
        "#print axioms hZ_6_16",
        "#print axioms cellTable6_16OfReceipt",
        "#print axioms cellTable6_16FromReceipt",
        "end",
        "end Uniform2754.ChainDetailed.Product.Cell6_16",
        "",
    ]

    data_lines = [
        "import Uniform2752FinalPProductCell6_16Defs",
        "import Uniform2752FinalPProductCell6_16GBankA",
        "import Uniform2752FinalPProductCell6_16GBankB",
        "import Uniform2752FinalPProductCell6_16EBankA1",
        "import Uniform2752FinalPProductCell6_16EBankA2",
        "import Uniform2752FinalPProductCell6_16EBankA3",
        "import Uniform2752FinalPProductCell6_16EBankA4",
        "import Uniform2752FinalPProductCell6_16EBankB1",
        "import Uniform2752FinalPProductCell6_16EBankB2",
        "import Uniform2752FinalPProductCell6_16EBankB3",
        "import Uniform2752FinalPProductCell6_16EBankB4",
        "",
        "/-!",
        "Statement and proofs; built by the lead before landing.",
        "",
        "Generated by `python3 -B -m generators.CandidateProductCell6_16`.",
        "",
        "Statement first. Assembly of `gBank6_16_eq`, `eBank6_16_eq`, split per-block and",
        "per-rank-slice `decide +kernel` checks (`wf_ok_all`, `step_ok_all`, `guard_ok`),",
        "`receipt6_16 : Product.Receipt 6 V6_16 O6_16 G6_16`, and concrete tables",
        "`cellTable6_16Of` / `cellTable6_16` for Product cell `(q, u) = (6, 16)` (`k = 0`, `i = 5`).",
        "Namespace `Uniform2754.ChainDetailed.Product.Cell6_16`.",
        "Status of pieces:",
        "* checked data and decided/proved properties (status (a)): `gBank6_16_eq` and `eBank6_16_eq`",
        "  (assembled from `GBankA`/`GBankB` and `EBankA1..A4`/`EBankB1..B4` via direct congruence",
        "  trees with zero `rw` unfolding), `wf_ok_all`, `step_ok_all`, `guard_ok`, `receipt6_16`,",
        "  `cellTable6_16Of`, and `cellTable6_16`;",
        "* open inputs (status (c), OPEN): `Cst : Reentry.PPage` taken as argument by `cellTable6_16`,",
        "  and `hfeeAt`, `M`, `rootCost` at `CellTableC.toData` / `CellTableC.bounds`.",
        "-/",
        "set_option autoImplicit false",
        "",
        "namespace Uniform2754.ChainDetailed.Product.Cell6_16",
        "",
        "set_option Elab.async false",
        "",
        "open Finset",
        "open Uniform2754.ChainCompact",
        "open Short2755.Primary.RootGame",
        "open Short2755.Primary.RootGame.Alias29",
        "set_option maxHeartbeats 20000000",
        "set_option maxRecDepth 64000",
        "set_option exponentiation.threshold 100000",
        "",
        "/-! ### Zero-`rw` Bank Equality Assembly from Slice Modules -/",
        "",
        "private theorem natBank_bit_eq {l₁ l₂ r₁ r₂ : NatBank} (hl : l₁ = l₂) (hr : r₁ = r₂) :",
        "    NatBank.bit l₁ r₁ = NatBank.bit l₂ r₂ := by",
        "  cases hl; cases hr; rfl",
        "",
        "private theorem edgeBank_bit_eq {l₁ l₂ r₁ r₂ : EdgeBank} (hl : l₁ = l₂) (hr : r₁ = r₂) :",
        "    EdgeBank.bit l₁ r₁ = EdgeBank.bit l₂ r₂ := by",
        "  cases hl; cases hr; rfl",
        "",
    ]

    g_unfold_rhs = _emit_bank_tree(lambda b, s: f"(NatBank.build f 6 {b} {s})", 5)
    g_congr_term = _emit_congr_tree(lambda b, _s: f"gSub_eq_{b}", "natBank_bit_eq", 5)
    data_lines += [
        "private theorem natBank_unfold5 (f : ℕ → ℕ) :",
        f"    NatBank.build f 11 0 1 = {g_unfold_rhs} := rfl",
        "",
        "theorem gBank6_16_eq : gBank6_16 = buildGuardFeeBank6 :=",
        f"  Eq.trans {g_congr_term} (natBank_unfold5 guardFeeLeaf6).symm",
        "",
    ]

    e_unfold_rhs = _emit_bank_tree(lambda b, s: f"(EdgeBank.build f 3 {b} {s})", 6)
    e_congr_term = _emit_congr_tree(lambda b, _s: f"eSub_eq_{b}", "edgeBank_bit_eq", 6)
    data_lines += [
        "private theorem edgeBank_unfold6 (f : ℕ → List CompactEdge) :",
        f"    EdgeBank.build f 9 0 1 = {e_unfold_rhs} := rfl",
        "",
        "theorem eBank6_16_eq : eBank6_16 = buildRankGroupBank6_16 :=",
        f"  Eq.trans {e_congr_term} (edgeBank_unfold6 rankGroupLeaf6_16).symm",
        "",
        "/-! ### Split Per-Block and Per-Slice `decide +kernel` Checks -/",
        "",
        "theorem checkRankInv6_ok : checkRankInv6 = true := by decide +kernel",
        "",
    ]

    for j in range(12):
        data_lines.append(
            f"private theorem wf_ok_{j}_0 : checkRange 0 231 (checkWellFormedAt {j} bank{j}_6_16) = true := by decide +kernel"
        )
        data_lines.append(
            f"private theorem wf_ok_{j}_1 : checkRange 231 462 (checkWellFormedAt {j} bank{j}_6_16) = true := by decide +kernel"
        )
        data_lines.append(
            f"private theorem wf_ok_{j} : checkRange 0 462 (checkWellFormedAt {j} bank{j}_6_16) = true :="
        )
        data_lines.append(f"  checkRange_join (by decide) (by decide) wf_ok_{j}_0 wf_ok_{j}_1")

    data_lines += [
        "",
        "theorem wf_ok_all (j : ℕ) (hj : j ≤ 11) :",
        "    checkRange 0 462 (checkWellFormedAt j (bankAt6_16 j)) = true := by",
        "  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j",
    ]
    for j in range(12):
        data_lines.append(f"  · exact wf_ok_{j}")
    data_lines += [
        "  · omega",
        "",
    ]

    for j in range(11):
        slice_names = []
        for idx, (lo, hi) in enumerate(slices_by_j[j]):
            thm_name = f"step_ok_{j}_{idx}"
            slice_names.append(thm_name)
            data_lines.append(
                f"private theorem {thm_name} : checkRange {lo} {hi} "
                f"(checkStepAt eBank6_16 panelOnes panelMask {j} bank{j}_6_16 bank{j + 1}_6_16) = true := by decide +kernel"
            )
        joined = _emit_join_chain(slice_names)
        data_lines.append(
            f"private theorem step_block_{j} : checkRange 0 462 "
            f"(checkStepAt eBank6_16 panelOnes panelMask {j} bank{j}_6_16 bank{j + 1}_6_16) = true :="
        )
        data_lines.append(f"  {joined}")
        data_lines.append("")

    data_lines += [
        "theorem step_ok_all (j : ℕ) (hj : j < 11) :",
        "    checkRange 0 462 (checkStepAt eBank6_16 panelOnes panelMask j",
        "      (bankAt6_16 j) (bankAt6_16 (j + 1))) = true := by",
        "  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j",
    ]
    for j in range(11):
        data_lines.append(f"  · exact step_block_{j}")
    data_lines += [
        "  · omega",
        "",
        "private theorem guard_ok_0 : checkRange 0 116 (checkGuardAt gBank6_16 bank11_6_16) = true := by decide +kernel",
        "private theorem guard_ok_1 : checkRange 116 232 (checkGuardAt gBank6_16 bank11_6_16) = true := by decide +kernel",
        "private theorem guard_ok_2 : checkRange 232 348 (checkGuardAt gBank6_16 bank11_6_16) = true := by decide +kernel",
        "private theorem guard_ok_3 : checkRange 348 462 (checkGuardAt gBank6_16 bank11_6_16) = true := by decide +kernel",
        "",
        "theorem guard_ok : checkRange 0 462 (checkGuardAt gBank6_16 bank11_6_16) = true :=",
        f"  {_emit_join_chain(['guard_ok_0', 'guard_ok_1', 'guard_ok_2', 'guard_ok_3'])}",
        "",
        "/-! ### Symbolic Bridge from Split Kernel Checks to `Receipt 6 V6_16 O6_16 G6_16` and `CellTableC 0 5` -/",
        "open scoped Classical",
        "noncomputable section",
        "",
        "theorem mem_genStates6 {s : Mix.State} (hc : Mix.count s ≤ 6) : s ∈ genStates6 := by",
        "  rcases s with ⟨k, x, y, h, w⟩",
        "  simp only [Mix.count] at hc",
        "  change k + x + y + h + w ≤ 6 at hc",
        "  simp only [genStates6, List.mem_flatMap, List.mem_map, List.mem_range]",
        "  exact ⟨k, by omega, x, by omega, y, by omega, h, by omega, w, by omega, rfl⟩",
        "",
        "theorem rank_state_inv {s : Mix.State} (hc : Mix.count s ≤ 6) :",
        "    Mix.rank 6 s < 462 ∧ stateByRank6.get (Mix.rank 6 s) = s := by",
        "  have h := checkRankInv6_ok",
        "  unfold checkRankInv6 at h",
        "  rw [List.all_eq_true] at h",
        "  have hs := h s (mem_genStates6 hc)",
        "  simpa [Bool.and_eq_true, decide_eq_true_eq] using hs",
        "",
        "theorem v6_16_eq_lane {j : ℕ} (hj : j ≤ 11) {s : Mix.State} (hs : Supported 6 j s)",
        "    {r : ℕ} (hr : r ≤ 48) :",
        "    V6_16 j s r = (readBankLane (bankAt6_16 j) s r : ℚ) := by",
        "  unfold V6_16 vNat6_16",
        "  have hsb : supportedB6 j s = true := (supportedB6_iff j s).mpr hs",
        "  simp [hj, hsb, hr]",
        "",
        "theorem bank_wellFormed {j : ℕ} (hj : j ≤ 11) {s : Mix.State} (hs : Supported 6 j s) :",
        "    ((bankAt6_16 j).get (Mix.rank 6 s)).1 < R144 ∧",
        "    (∀ r < 48, readBankLane (bankAt6_16 j) s (r + 1) ≤",
        "      readBankLane (bankAt6_16 j) s r) ∧",
        "    (∀ k < 72, _root_.Alias29.Radix.unpack R144",
        "      ((bankAt6_16 j).get (Mix.rank 6 s)).2 k =",
        "      readBankLane (bankAt6_16 j) s (if k < 4 then 0 else min 48 (k - 3))) := by",
        "  obtain ⟨hrlt, hsinv⟩ := rank_state_inv (hs.count_le.trans (by decide))",
        "  have hsb : supportedB6 j s = true := (supportedB6_iff j s).mpr hs",
        "  have h := checkRange_zero (wf_ok_all j hj) hrlt",
        "  unfold checkWellFormedAt at h",
        "  dsimp only at h",
        "  rw [hsinv, if_pos hsb] at h",
        "  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h",
        "  refine ⟨h.1.1, h.1.2, ?_⟩",
        "  intro k hk",
        "  rw [← fieldAt_eq 144]",
        "  exact h.2 k hk",
        "",
        "theorem readBankLane_le_zero (b : PairBank) (s : Mix.State)",
        "    (hanti : ∀ r < 48, readBankLane b s (r + 1) ≤ readBankLane b s r) :",
        "    ∀ r ≤ 48, readBankLane b s r ≤ (b.get (Mix.rank 6 s)).1 := by",
        "  have h0 : readBankLane b s 0 = (b.get (Mix.rank 6 s)).1 := by simp [readBankLane, pairLane]",
        "  intro r hr",
        "  rw [← h0]",
        "  induction r with",
        "  | zero => exact le_rfl",
        "  | succ r ih => exact (hanti r (by omega)).trans (ih (by omega))",
        "",
        "theorem rep144_eq_encode (n : ℕ) :",
        "    rep144 n = _root_.Alias29.Radix.encode R144 n (fun _ => 1) := by",
        "  have e : (R144 - 1) * _root_.Alias29.Radix.encode R144 n (fun _ => 1) + 1 = R144 ^ n := by",
        "    induction n with",
        "    | zero => simp [_root_.Alias29.Radix.encode]",
        "    | succ n ih =>",
        "        unfold _root_.Alias29.Radix.encode at *",
        "        rw [sum_range_succ, mul_add, one_mul, pow_succ, add_right_comm, ih]",
        "        have h1 : 1 ≤ R144 := by unfold R144; decide",
        "        calc R144 ^ n + (R144 - 1) * R144 ^ n",
        "            = ((R144 - 1) + 1) * R144 ^ n := by ring",
        "          _ = R144 * R144 ^ n := by rw [Nat.sub_add_cancel h1]",
        "          _ = R144 ^ n * R144 := by ring",
        "  unfold rep144",
        "  have hpos : 0 < R144 - 1 := by unfold R144; decide",
        "  rw [← e, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hpos]",
        "",
        "theorem unpack_mul_panelOnes (x i : ℕ) (hx : x < R144) (hi : i < 48) :",
        "    _root_.Alias29.Radix.unpack R144 (x * panelOnes) i = x := by",
        "  unfold panelOnes",
        "  rw [rep144_eq_encode]",
        "  have he : x * _root_.Alias29.Radix.encode R144 48 (fun _ => 1) =",
        "      _root_.Alias29.Radix.encode R144 48 (fun _ => x) := by",
        "    unfold _root_.Alias29.Radix.encode",
        "    rw [mul_sum]",
        "    exact sum_congr rfl fun _ _ => by ring",
        "  rw [he]",
        "  exact _root_.Alias29.Radix.extract R144 (by unfold R144; decide) 48",
        "    (fun _ => x) (fun _ _ => hx) i hi",
        "",
        "theorem panelMask_eq_mod (x : ℕ) : x &&& panelMask = x % (R144 ^ 48) := by",
        "  unfold panelMask",
        "  have hp : 2 ^ (144 * 48) = R144 ^ 48 := by unfold R144; rw [← pow_mul]",
        "  rw [Nat.and_two_pow_sub_one_eq_mod, hp]",
        "",
        "theorem unpack_shift_mask (pad offset i : ℕ) (hi : i < 48) :",
        "    _root_.Alias29.Radix.unpack R144 ((pad >>> (144 * offset)) &&& panelMask) i =",
        "      _root_.Alias29.Radix.unpack R144 pad (offset + i) := by",
        "  rw [panelMask_eq_mod, _root_.Alias29.Radix.clipEntry R144 _ 48 i hi]",
        "  exact _root_.Alias29.Radix.shiftEntry 144 pad i offset",
        "",
        "theorem pad_idx_eq_cl (offset i : ℕ) :",
        "    (if offset + i < 4 then 0 else min 48 (offset + i - 3)) =",
        "      cl (i + 1) ((offset : ℤ) - 4) := by",
        "  unfold cl",
        "  rw [if_neg (Nat.succ_ne_zero i)]",
        "  by_cases h : offset + i < 4",
        "  · rw [if_pos h]; omega",
        "  · rw [if_neg h]; omega",
        "",
        "theorem unpack_add_bounded {t₁ p₁ t₂ p₂ : ℕ} {f₁ f₂ : ℕ → ℕ}",
        "    (h₁ : ∀ i < 48, _root_.Alias29.Radix.unpack R144 p₁ i = f₁ i ∧ f₁ i ≤ t₁)",
        "    (h₂ : ∀ i < 48, _root_.Alias29.Radix.unpack R144 p₂ i = f₂ i ∧ f₂ i ≤ t₂)",
        "    (hlt : t₁ + t₂ < R144) :",
        "    ∀ i < 48,",
        "      _root_.Alias29.Radix.unpack R144 (p₁ + p₂) i = f₁ i + f₂ i ∧",
        "      f₁ i + f₂ i ≤ t₁ + t₂ := by",
        "  intro i hi",
        "  refine ⟨?_, Nat.add_le_add (h₁ i hi).2 (h₂ i hi).2⟩",
        "  rw [_root_.Alias29.Radix.addAt R144 p₁ p₂ i]",
        "  · rw [(h₁ i hi).1, (h₂ i hi).1]",
        "  · intro j hj",
        "    have hj48 : j < 48 := lt_of_le_of_lt hj hi",
        "    rw [(h₁ j hj48).1, (h₂ j hj48).1]",
        "    exact lt_of_le_of_lt (Nat.add_le_add (h₁ j hj48).2 (h₂ j hj48).2) hlt",
        "",
        "theorem unpack_scale_bounded (c : ℕ) {t p : ℕ} {f : ℕ → ℕ}",
        "    (h : ∀ i < 48, _root_.Alias29.Radix.unpack R144 p i = f i ∧ f i ≤ t)",
        "    (hlt : c * t < R144) :",
        "    ∀ i < 48,",
        "      _root_.Alias29.Radix.unpack R144 (c * p) i = c * f i ∧",
        "      c * f i ≤ c * t := by",
        "  intro i hi",
        "  refine ⟨?_, Nat.mul_le_mul_left c (h i hi).2⟩",
        "  rw [_root_.Alias29.Radix.scaleAt R144 c p i]",
        "  · rw [(h i hi).1]",
        "  · intro j hj",
        "    have hj48 : j < 48 := lt_of_le_of_lt hj hi",
        "    rw [(h j hj48).1]",
        "    exact lt_of_le_of_lt (Nat.mul_le_mul_left c (h j hj48).2) hlt",
        "",
        "theorem unpack_const_bounded (c : ℕ) (hlt : c < R144) :",
        "    ∀ i < 48,",
        "      _root_.Alias29.Radix.unpack R144 (c * panelOnes) i = c ∧ c ≤ c :=",
        "  fun i hi => ⟨unpack_mul_panelOnes c i hlt hi, le_rfl⟩",
        "",
        "theorem sum_edgeShiftSum (shifts : List (ℕ × ℕ))",
        "    (h : ∀ p ∈ shifts, p.1 < 20) (g : ℕ → ℕ) :",
        "    (∑ ν ∈ range 20, edgeShiftSum shifts ν * g ν) =",
        "      (shifts.map fun p => p.2 * g p.1).sum := by",
        "  induction shifts with",
        "  | nil => simp [edgeShiftSum]",
        "  | cons p rest ih =>",
        "      have hs : p.1 ∈ range 20 := mem_range.mpr (h p (List.mem_cons.mpr (Or.inl rfl)))",
        "      have hrest : ∀ q ∈ rest, q.1 < 20 := fun q hq => h q (List.mem_cons.mpr (Or.inr hq))",
        "      simp only [edgeShiftSum, add_mul, sum_add_distrib, ite_mul, zero_mul,",
        "        ih hrest, List.map_cons, List.sum_cons]",
        "      congr 1",
        "      rw [← sum_erase_add _ _ hs]",
        "      have hz : ∑ x ∈ (range 20).erase p.1, (if p.1 = x then p.2 * g x else 0) = 0 := by",
        "        refine sum_eq_zero fun x hx => ?_",
        "        have hne : p.1 ≠ x := (mem_erase.mp hx).1.symm",
        "        rw [if_neg hne]",
        "      rw [hz, zero_add, if_pos rfl]",
        "",
        "def shiftsLaneSum (b : PairBank) (ns : Mix.State) (r shift : ℕ) : List (ℕ × ℕ) → ℕ",
        "  | [] => 0",
        "  | p :: rest =>",
        "      p.2 * readBankLane b ns (cl r (((p.1 : ℤ) + 1) - 5 + (shift : ℤ))) +",
        "        shiftsLaneSum b ns r shift rest",
        "",
        "theorem shiftsLaneSum_eq_map (b : PairBank) (ns : Mix.State) (r shift : ℕ)",
        "    (shifts : List (ℕ × ℕ)) :",
        "    shiftsLaneSum b ns r shift shifts =",
        "      (shifts.map fun p => p.2 * readBankLane b ns (cl r (((p.1 : ℤ) + 1) - 5 + (shift : ℤ)))).sum := by",
        "  induction shifts with",
        "  | nil => rfl",
        "  | cons p rest ih => simp only [shiftsLaneSum, List.map_cons, List.sum_cons, ih]",
        "",
        "theorem shiftsLaneSum_zero (b : PairBank) (ns : Mix.State) (shift : ℕ)",
        "    (shifts : List (ℕ × ℕ)) :",
        "    shiftsLaneSum b ns 0 shift shifts =",
        "      (shiftsAcc (b.get (Mix.rank 6 ns)).1 (b.get (Mix.rank 6 ns)).2",
        "        panelMask shift shifts).1 := by",
        "  have h0 : readBankLane b ns 0 = (b.get (Mix.rank 6 ns)).1 := by simp [readBankLane, pairLane]",
        "  induction shifts with",
        "  | nil => rfl",
        "  | cons p rest ih => simp only [shiftsLaneSum, shiftsAcc, cl_zero, h0, ih]",
        "",
        "theorem shiftsAcc_unpack (b : PairBank) (ns : Mix.State)",
        "    (hanti : ∀ r ≤ 48, readBankLane b ns r ≤ (b.get (Mix.rank 6 ns)).1)",
        "    (hpad : ∀ k < 72, _root_.Alias29.Radix.unpack R144 (b.get (Mix.rank 6 ns)).2 k =",
        "      readBankLane b ns (if k < 4 then 0 else min 48 (k - 3)))",
        "    (shift : ℕ) (hshift : shift ≤ 4) (shifts : List (ℕ × ℕ))",
        "    (hidx : ∀ p ∈ shifts, p.1 < 20)",
        "    (htop : (shiftsAcc (b.get (Mix.rank 6 ns)).1 (b.get (Mix.rank 6 ns)).2",
        "      panelMask shift shifts).1 < R144) :",
        "    ∀ i < 48,",
        "      _root_.Alias29.Radix.unpack R144",
        "        (shiftsAcc (b.get (Mix.rank 6 ns)).1 (b.get (Mix.rank 6 ns)).2",
        "          panelMask shift shifts).2 i =",
        "        shiftsLaneSum b ns (i + 1) shift shifts ∧",
        "      shiftsLaneSum b ns (i + 1) shift shifts ≤",
        "        (shiftsAcc (b.get (Mix.rank 6 ns)).1 (b.get (Mix.rank 6 ns)).2",
        "          panelMask shift shifts).1 := by",
        "  induction shifts with",
        "  | nil =>",
        "      intro i _",
        "      rw [_root_.Alias29.Radix.field]",
        "      simp [shiftsAcc, shiftsLaneSum]",
        "  | cons p rest ih =>",
        "      simp only [shiftsAcc, shiftsLaneSum] at htop ⊢",
        "      have hp20 : p.1 < 20 := hidx p (List.mem_cons.mpr (Or.inl rfl))",
        "      have hrest : ∀ q ∈ rest, q.1 < 20 := fun q hq => hidx q (List.mem_cons.mpr (Or.inr hq))",
        "      have hhead :",
        "          ∀ i < 48,",
        "            _root_.Alias29.Radix.unpack R144",
        "              (((b.get (Mix.rank 6 ns)).2 >>> (144 * (p.1 + shift))) &&& panelMask) i =",
        "              readBankLane b ns (cl (i + 1) (((p.1 : ℤ) + 1) - 5 + (shift : ℤ))) ∧",
        "            readBankLane b ns (cl (i + 1) (((p.1 : ℤ) + 1) - 5 + (shift : ℤ))) ≤",
        "              (b.get (Mix.rank 6 ns)).1 := by",
        "        intro i hi",
        "        refine ⟨?_, hanti _ (cl_le _ _)⟩",
        "        rw [unpack_shift_mask _ (p.1 + shift) i hi, hpad (p.1 + shift + i) (by omega),",
        "          pad_idx_eq_cl (p.1 + shift) i]",
        "        have hz : (((p.1 + shift : ℕ) : ℤ) - 4) = ((p.1 : ℤ) + 1) - 5 + (shift : ℤ) := by",
        "          push_cast; ring",
        "        rw [hz]",
        "      exact unpack_add_bounded",
        "        (unpack_scale_bounded p.2 hhead (by omega))",
        "        (ih hrest (by omega)) htop",
        "",
        "def edgesLaneSum (b : PairBank) (s : Mix.State) (m older r shift : ℕ) :",
        "    List CompactEdge → ℕ",
        "  | [] => 0",
        "  | e :: rest =>",
        "      let ns := nextState6 s m older e",
        "      (e.flatW * readBankLane b ns 0 + shiftsLaneSum b ns r shift e.shifts) +",
        "        edgesLaneSum b s m older r shift rest",
        "",
        "theorem edgesLaneSum_zero (b : PairBank) (s : Mix.State) (m older shift : ℕ)",
        "    (es : List CompactEdge) :",
        "    edgesLaneSum b s m older 0 shift es =",
        "      (edgesAcc b panelOnes panelMask s.k s.x s.y m older shift es).1 := by",
        "  induction es with",
        "  | nil => rfl",
        "  | cons e rest ih =>",
        "      have h0 : readBankLane b (nextState6 s m older e) 0 =",
        "          (b.get (Mix.rank 6 (nextState6 s m older e))).1 := by simp [readBankLane, pairLane]",
        "      have hns : nextStateKXY s.k s.x s.y m older e = nextState6 s m older e := rfl",
        "      simp only [edgesLaneSum, edgesAcc, canonNat_eq, hns, h0, shiftsLaneSum_zero, ih]",
        "",
        "theorem edgesAcc_unpack {j : ℕ} (hj : j < 11) (s : Mix.State) (m older shift : ℕ)",
        "    (hshift : shift ≤ 4) (es : List CompactEdge)",
        "    (hes : ∀ e ∈ es, Supported 6 (j + 1) (nextState6 s m older e) ∧",
        "      ∀ p ∈ e.shifts, p.1 < 20)",
        "    (htop : (edgesAcc (bankAt6_16 (j + 1)) panelOnes panelMask",
        "      s.k s.x s.y m older shift es).1 < R144) :",
        "    ∀ i < 48,",
        "      _root_.Alias29.Radix.unpack R144",
        "        (edgesAcc (bankAt6_16 (j + 1)) panelOnes panelMask",
        "          s.k s.x s.y m older shift es).2 i =",
        "        edgesLaneSum (bankAt6_16 (j + 1)) s m older (i + 1) shift es ∧",
        "      edgesLaneSum (bankAt6_16 (j + 1)) s m older (i + 1) shift es ≤",
        "        (edgesAcc (bankAt6_16 (j + 1)) panelOnes panelMask",
        "          s.k s.x s.y m older shift es).1 := by",
        "  induction es with",
        "  | nil =>",
        "      intro i _",
        "      rw [_root_.Alias29.Radix.field]",
        "      simp [edgesAcc, edgesLaneSum]",
        "  | cons e rest ih =>",
        "      have hns : nextStateKXY s.k s.x s.y m older e = nextState6 s m older e := rfl",
        "      simp only [edgesAcc, edgesLaneSum, canonNat_eq, hns] at htop ⊢",
        "      have he := hes e (List.mem_cons.mpr (Or.inl rfl))",
        "      have hrest := fun e' he' => hes e' (List.mem_cons.mpr (Or.inr he'))",
        "      have wf := bank_wellFormed (by omega : j + 1 ≤ 11) he.1",
        "      have h0 : readBankLane (bankAt6_16 (j + 1)) (nextState6 s m older e) 0 =",
        "          ((bankAt6_16 (j + 1)).get (Mix.rank 6 (nextState6 s m older e))).1 := by",
        "        simp [readBankLane, pairLane]",
        "      rw [h0]",
        "      exact unpack_add_bounded",
        "        (unpack_add_bounded",
        "          (unpack_const_bounded _ (by omega))",
        "          (shiftsAcc_unpack _ _ (readBankLane_le_zero _ _ wf.2.1) wf.2.2 shift hshift e.shifts he.2 (by omega))",
        "          (by omega))",
        "        (ih hrest (by omega)) htop",
        "",
        "def termsLaneSum (eBank : EdgeBank) (b : PairBank)",
        "    (sh : ℕ) (s : Mix.State) (r : ℕ) : List RawTerm → ℕ",
        "  | [] => 0",
        "  | tm :: rest =>",
        "      tm.2.2.2.2 * edgesLaneSum b s tm.1 tm.2.2.1 r tm.2.2.2.1",
        "        (eBank.get (groupIdx6 sh tm.2.1 s.k tm.1)) +",
        "      termsLaneSum eBank b sh s r rest",
        "",
        "theorem termsLaneSum_zero (eBank : EdgeBank) (b : PairBank)",
        "    (sh : ℕ) (s : Mix.State) (tms : List RawTerm) :",
        "    termsLaneSum eBank b sh s 0 tms =",
        "      (termsAcc eBank b panelOnes panelMask sh s tms).1 := by",
        "  induction tms with",
        "  | nil => rfl",
        "  | cons tm rest ih => simp only [termsLaneSum, termsAcc, canonNat_eq, edgesLaneSum_zero, ih]",
        "",
        "theorem termsAcc_unpack {j : ℕ} (hj : j < 11) (sh : ℕ) (s : Mix.State)",
        "    (tms : List RawTerm)",
        "    (htms : ∀ tm ∈ tms, tm.2.2.2.1 ≤ 4 ∧",
        "      ∀ e ∈ eBank6_16.get (groupIdx6 sh tm.2.1 s.k tm.1),",
        "        Supported 6 (j + 1) (nextState6 s tm.1 tm.2.2.1 e) ∧",
        "        ∀ p ∈ e.shifts, p.1 < 20)",
        "    (htop : (termsAcc eBank6_16 (bankAt6_16 (j + 1))",
        "      panelOnes panelMask sh s tms).1 < R144) :",
        "    ∀ i < 48,",
        "      _root_.Alias29.Radix.unpack R144",
        "        (termsAcc eBank6_16 (bankAt6_16 (j + 1))",
        "          panelOnes panelMask sh s tms).2 i =",
        "        termsLaneSum eBank6_16 (bankAt6_16 (j + 1)) sh s (i + 1) tms ∧",
        "      termsLaneSum eBank6_16 (bankAt6_16 (j + 1)) sh s (i + 1) tms ≤",
        "        (termsAcc eBank6_16 (bankAt6_16 (j + 1))",
        "          panelOnes panelMask sh s tms).1 := by",
        "  induction tms with",
        "  | nil =>",
        "      intro i _",
        "      rw [_root_.Alias29.Radix.field]",
        "      simp [termsAcc, termsLaneSum]",
        "  | cons tm rest ih =>",
        "      simp only [termsAcc, termsLaneSum, canonNat_eq] at htop ⊢",
        "      have htm := htms tm (List.mem_cons.mpr (Or.inl rfl))",
        "      have hrest := fun tm' h' => htms tm' (List.mem_cons.mpr (Or.inr h'))",
        "      have hprod_lt : tm.2.2.2.2 * (edgesAcc (bankAt6_16 (j + 1)) panelOnes panelMask",
        "          s.k s.x s.y tm.1 tm.2.2.1 tm.2.2.2.1",
        "          (eBank6_16.get (groupIdx6 sh tm.2.1 s.k tm.1))).1 < R144 :=",
        "        lt_of_le_of_lt (Nat.le_add_right _ _) htop",
        "      have hr_lt : (termsAcc eBank6_16 (bankAt6_16 (j + 1))",
        "          panelOnes panelMask sh s rest).1 < R144 :=",
        "        lt_of_le_of_lt (Nat.le_add_left _ _) htop",
        "      rcases Nat.eq_zero_or_pos tm.2.2.2.2 with hz | hpos",
        "      · simp only [hz, Nat.zero_mul, Nat.zero_add] at htop ⊢",
        "        exact ih hrest htop",
        "      · have hc_le : (edgesAcc (bankAt6_16 (j + 1)) panelOnes panelMask",
        "            s.k s.x s.y tm.1 tm.2.2.1 tm.2.2.2.1",
        "            (eBank6_16.get (groupIdx6 sh tm.2.1 s.k tm.1))).1 ≤",
        "          tm.2.2.2.2 * (edgesAcc (bankAt6_16 (j + 1)) panelOnes panelMask",
        "            s.k s.x s.y tm.1 tm.2.2.1 tm.2.2.2.1",
        "            (eBank6_16.get (groupIdx6 sh tm.2.1 s.k tm.1))).1 := by",
        "          have hm := Nat.mul_le_mul_right",
        "            (edgesAcc (bankAt6_16 (j + 1)) panelOnes panelMask",
        "              s.k s.x s.y tm.1 tm.2.2.1 tm.2.2.2.1",
        "              (eBank6_16.get (groupIdx6 sh tm.2.1 s.k tm.1))).1",
        "            (show 1 ≤ tm.2.2.2.2 from hpos)",
        "          rwa [Nat.one_mul] at hm",
        "        have hc_lt : (edgesAcc (bankAt6_16 (j + 1)) panelOnes panelMask",
        "            s.k s.x s.y tm.1 tm.2.2.1 tm.2.2.2.1",
        "            (eBank6_16.get (groupIdx6 sh tm.2.1 s.k tm.1))).1 < R144 :=",
        "          lt_of_le_of_lt hc_le hprod_lt",
        "        exact unpack_add_bounded",
        "          (unpack_scale_bounded tm.2.2.2.2",
        "            (edgesAcc_unpack hj s tm.1 tm.2.2.1 tm.2.2.2.1 htm.1 _ htm.2 hc_lt) hprod_lt)",
        "          (ih hrest hr_lt) htop",
        "",
        "theorem stepSum_eq_nat {j : ℕ} (hj : j < 11) {s : Mix.State}",
        "    {r : ℕ} (hr : r ≤ 48)",
        "    (htms : ∀ tm ∈ (rawOffers6_16 j s).2, tm.2.2.2.1 ≤ 4 ∧",
        "      ∀ e ∈ eBank6_16.get (groupIdx6 (shapeOf6_16 j) tm.2.1 s.k tm.1),",
        "        Supported 6 (j + 1) (nextState6 s tm.1 tm.2.2.1 e) ∧",
        "        ∀ p ∈ e.shifts, p.1 < 20) :",
        "    stepSum V6_16 (j + 1) r (O6_16.payment j s) (O6_16.items j s) =",
        "      (((rawOffers6_16 j s).1 +",
        "        termsLaneSum eBank6_16 (bankAt6_16 (j + 1))",
        "          (shapeOf6_16 j) s r (rawOffers6_16 j s).2 : ℕ) : ℚ) := by",
        "  unfold stepSum O6_16",
        "  dsimp only",
        "  push_cast",
        "  congr 1",
        "  have hterms : ∀ tms : List RawTerm,",
        "      (∀ tm ∈ tms, tm.2.2.2.1 ≤ 4 ∧",
        "        ∀ e ∈ eBank6_16.get (groupIdx6 (shapeOf6_16 j) tm.2.1 s.k tm.1),",
        "          Supported 6 (j + 1) (nextState6 s tm.1 tm.2.2.1 e) ∧",
        "          ∀ p ∈ e.shifts, p.1 < 20) →",
        "      ((tms.map (mkItem6_16 (shapeOf6_16 j) s)).map (Item.value V6_16 (j + 1) r)).sum =",
        "        (termsLaneSum eBank6_16 (bankAt6_16 (j + 1))",
        "          (shapeOf6_16 j) s r tms : ℚ) := by",
        "    intro tms hsub",
        "    induction tms with",
        "    | nil => simp [termsLaneSum]",
        "    | cons tm rest ih =>",
        "        have htm := hsub tm (List.mem_cons.mpr (Or.inl rfl))",
        "        have hrest := fun tm' h' => hsub tm' (List.mem_cons.mpr (Or.inr h'))",
        "        simp only [List.map_cons, List.sum_cons, termsLaneSum, ih hrest,",
        "          Nat.cast_add, Nat.cast_mul]",
        "        congr 1",
        "        unfold Item.value mkItem6_16 rankGroup6_16",
        "        dsimp only",
        "        congr 1",
        "        have hedges : ∀ es : List CompactEdge,",
        "            (∀ e ∈ es, Supported 6 (j + 1) (nextState6 s tm.1 tm.2.2.1 e) ∧",
        "              ∀ p ∈ e.shifts, p.1 < 20) →",
        "            ((es.map fun e => (nextState6 s tm.1 tm.2.2.1 e, edgeVec e)).map",
        "              fun p => laneMix V6_16 (j + 1) p.1 r tm.2.2.2.1 p.2).sum =",
        "              (edgesLaneSum (bankAt6_16 (j + 1)) s tm.1 tm.2.2.1 r tm.2.2.2.1 es : ℚ) := by",
        "          intro es hesub",
        "          induction es with",
        "          | nil => simp [edgesLaneSum]",
        "          | cons e erest ihe =>",
        "              have he := hesub e (List.mem_cons.mpr (Or.inl rfl))",
        "              have herest := fun e' h' => hesub e' (List.mem_cons.mpr (Or.inr h'))",
        "              simp only [List.map_cons, List.sum_cons, edgesLaneSum, ihe herest, Nat.cast_add]",
        "              congr 1",
        "              unfold laneMix",
        "              rw [v6_16_eq_lane (by omega) he.1 (by omega : 0 ≤ 48)]",
        "              have hcl : ∀ ν ∈ range 20,",
        "                  edgeVec e (ν + 1) * V6_16 (j + 1) (nextState6 s tm.1 tm.2.2.1 e)",
        "                    (cl r (((ν : ℤ) + 1) - 5 + (tm.2.2.2.1 : ℤ))) =",
        "                  ((edgeShiftSum e.shifts ν *",
        "                    readBankLane (bankAt6_16 (j + 1)) (nextState6 s tm.1 tm.2.2.1 e)",
        "                      (cl r (((ν : ℤ) + 1) - 5 + (tm.2.2.2.1 : ℤ))) : ℕ) : ℚ) := by",
        "                intro ν _",
        "                rw [v6_16_eq_lane (by omega) he.1 (cl_le _ _)]",
        "                simp [edgeVec]",
        "              rw [sum_congr rfl hcl, ← Nat.cast_sum, sum_edgeShiftSum e.shifts he.2,",
        "                ← shiftsLaneSum_eq_map]",
        "              simp [edgeVec]",
        "        exact hedges _ htm.2",
        "  exact hterms _ htms",
        "",
        "theorem step_checked {j : ℕ} (hj : j < 11) {s : Mix.State} (hs : Supported 6 j s) :",
        "    (∀ tm ∈ (rawOffers6_16 j s).2, tm.2.2.2.1 ≤ 4 ∧",
        "      ∀ e ∈ eBank6_16.get (groupIdx6 (shapeOf6_16 j) tm.2.1 s.k tm.1),",
        "        Supported 6 (j + 1) (nextState6 s tm.1 tm.2.2.1 e) ∧",
        "        ∀ p ∈ e.shifts, p.1 < 20) ∧",
        "    (let ap := stepAcc6_16 eBank6_16 panelOnes panelMask j",
        "      (bankAt6_16 (j + 1)) s",
        "     ap.1 < R144 ∧ ap.1 ≤ 2 ^ 68 * readBankLane (bankAt6_16 j) s 0 ∧",
        "     ∀ i < 48, _root_.Alias29.Radix.unpack R144 ap.2 i ≤",
        "       2 ^ 68 * readBankLane (bankAt6_16 j) s (i + 1)) := by",
        "  obtain ⟨hrlt, hsinv⟩ := rank_state_inv (hs.count_le.trans (by decide))",
        "  have hsb : supportedB6 j s = true := (supportedB6_iff j s).mpr hs",
        "  have h := checkRange_zero (step_ok_all j hj) hrlt",
        "  unfold checkStepAt at h",
        "  dsimp only at h",
        "  rw [hsinv, if_pos hsb] at h",
        "  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h",
        "  refine ⟨?_, h.1.1.2, h.1.2, ?_⟩",
        "  · intro tm htm",
        "    have ht := h.1.1.1 tm htm",
        "    refine ⟨ht.1, ?_⟩",
        "    intro e he",
        "    have hee := ht.2 e he",
        "    exact ⟨(supportedB6_iff _ _).mp hee.1, hee.2⟩",
        "  · intro i hi",
        "    rw [← fieldAt_eq 144]",
        "    exact h.2 i hi",
        "",
        "/-- Complete `Receipt` instance for Product cell `(q, u) = (6, 16)`. -/",
        "theorem receipt6_16 : Receipt 6 V6_16 O6_16 G6_16 where",
        "  nz := by",
        "    intro j _ s _ r _",
        "    unfold V6_16",
        "    exact Nat.cast_nonneg _",
        "  anti := by",
        "    intro j hj s hs r hr",
        "    rw [v6_16_eq_lane hj hs (by omega), v6_16_eq_lane hj hs (by omega)]",
        "    exact Nat.cast_le.mpr ((bank_wellFormed hj hs).2.1 r hr)",
        "  wt := by",
        "    intro j hj s hs it hit",
        "    have hchk := (step_checked hj hs).1",
        "    unfold O6_16 at hit",
        "    dsimp only at hit",
        "    rw [List.mem_map] at hit",
        "    rcases hit with ⟨tm, htm, rfl⟩",
        "    refine ⟨Nat.cast_nonneg _, ?_⟩",
        "    intro p hp",
        "    unfold mkItem6_16 rankGroup6_16 at hp",
        "    dsimp only at hp",
        "    rw [List.mem_map] at hp",
        "    rcases hp with ⟨e, he, rfl⟩",
        "    exact ⟨((hchk tm htm).2 e he).1, edgeVec_nonneg e⟩",
        "  step := by",
        "    intro j hj s hs r hr",
        "    obtain ⟨htms, hlt, h0, hpos⟩ := step_checked hj hs",
        "    unfold StepHolds",
        "    rw [stepSum_eq_nat hj hr htms, v6_16_eq_lane (by omega) hs hr]",
        "    have hcast : (2 : ℚ) ^ 68 * (readBankLane (bankAt6_16 j) s r : ℚ) =",
        "        ((2 ^ 68 * readBankLane (bankAt6_16 j) s r : ℕ) : ℚ) := by push_cast; ring",
        "    rw [hcast]",
        "    apply Nat.cast_le.mpr",
        "    cases r with",
        "    | zero =>",
        "        rw [termsLaneSum_zero]",
        "        exact h0",
        "    | succ i =>",
        "        have hi : i < 48 := by omega",
        "        have hlt' : (rawOffers6_16 j s).1 +",
        "            (termsAcc eBank6_16 (bankAt6_16 (j + 1))",
        "              panelOnes panelMask (shapeOf6_16 j) s (rawOffers6_16 j s).2).1 < R144 := hlt",
        "        have hunp :=",
        "          unpack_add_bounded",
        "            (unpack_const_bounded (rawOffers6_16 j s).1 (by omega))",
        "            (termsAcc_unpack hj (shapeOf6_16 j) s (rawOffers6_16 j s).2 htms (by omega))",
        "            hlt' i hi",
        "        have h1 : _root_.Alias29.Radix.unpack R144",
        "            (stepAcc6_16 eBank6_16 panelOnes panelMask j",
        "              (bankAt6_16 (j + 1)) s).2 i =",
        "            (rawOffers6_16 j s).1 +",
        "              termsLaneSum eBank6_16 (bankAt6_16 (j + 1))",
        "                (shapeOf6_16 j) s (i + 1) (rawOffers6_16 j s).2 := hunp.1",
        "        rw [← h1]",
        "        exact hpos i hi",
        "  last := by",
        "    intro s hs r hr",
        "    obtain ⟨hrlt, hsinv⟩ := rank_state_inv (hs.count_le.trans (by decide))",
        "    have hsb : supportedB6 11 s = true := (supportedB6_iff 11 s).mpr hs",
        "    have h := checkRange_zero guard_ok hrlt",
        "    unfold checkGuardAt at h",
        "    dsimp only at h",
        "    rw [hsinv, if_pos hsb] at h",
        "    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h",
        "    have hr49 : r < 49 := by omega",
        "    have hle := h r hr49",
        "    unfold G6_16 guardNum6",
        "    rw [v6_16_eq_lane (by decide) hs hr]",
        "    have hden : (0 : ℚ) < (guardDen6 s : ℚ) := by",
        "      unfold guardDen6",
        "      exact Nat.cast_pos.mpr (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))",
        "    rw [div_le_iff₀ hden, ← Nat.cast_mul]",
        "    exact Nat.cast_le.mpr hle",
        "",
        "/-- Concrete `Reentry.CellTableC 0 5` for Product cell `(q, u) = (6, 16)` (`k = 0, i = 5`),",
        "    parameterized by the open physical model carriers `(C, ν, Z, hZ, Cst)`. -/",
        "def cellTable6_16Of {C : Type} [Fintype C]",
        "    (ν : Fin 6 → Short2755.Primary.RateAudit.Law C)",
        "    (Z : Fin 6 → C → ℚ) (hZ : ∀ j c, 0 ≤ Z j c)",
        "    (Cst : Reentry.PPage) : Reentry.CellTableC 0 5 :=",
        "  cellTable6_16OfReceipt receipt6_16 ν Z hZ Cst",
        "",
        "/-- Concrete `Reentry.CellTableC 0 5` for Product cell `(q, u) = (6, 16)` (`k = 0, i = 5`),",
        "    with concrete carriers `(ι := Fin 6, C := C6_16, ν := ν6_16, Z := Z6_16, hZ := hZ_6_16)`",
        "    and open physical remaining-play cost page `Cst : Reentry.PPage`. -/",
        "def cellTable6_16 (Cst : Reentry.PPage) : Reentry.CellTableC 0 5 :=",
        "  cellTable6_16FromReceipt receipt6_16 Cst",
        "",
        "#print axioms wf_ok_all",
        "#print axioms step_ok_all",
        "#print axioms guard_ok",
        "#print axioms gBank6_16_eq",
        "#print axioms eBank6_16_eq",
        "#print axioms receipt6_16",
        "#print axioms cellTable6_16Of",
        "#print axioms cellTable6_16",
        "end",
        "end Uniform2754.ChainDetailed.Product.Cell6_16",
        "",
    ]
    return {
        "src/Uniform2752FinalPProductCell6_16Defs.lean": "\n".join(defs_lines).encode("utf-8"),
        "src/Uniform2752FinalPProductCell6_16GBankA.lean": _emit_gbank_slice_module(0, 16, "first"),
        "src/Uniform2752FinalPProductCell6_16GBankB.lean": _emit_gbank_slice_module(16, 32, "second"),
        "src/Uniform2752FinalPProductCell6_16EBankA1.lean": _emit_ebank_slice_module(0, 8, "first"),
        "src/Uniform2752FinalPProductCell6_16EBankA2.lean": _emit_ebank_slice_module(8, 16, "second"),
        "src/Uniform2752FinalPProductCell6_16EBankA3.lean": _emit_ebank_slice_module(16, 24, "third"),
        "src/Uniform2752FinalPProductCell6_16EBankA4.lean": _emit_ebank_slice_module(24, 32, "fourth"),
        "src/Uniform2752FinalPProductCell6_16EBankB1.lean": _emit_ebank_slice_module(32, 40, "fifth"),
        "src/Uniform2752FinalPProductCell6_16EBankB2.lean": _emit_ebank_slice_module(40, 48, "sixth"),
        "src/Uniform2752FinalPProductCell6_16EBankB3.lean": _emit_ebank_slice_module(48, 56, "seventh"),
        "src/Uniform2752FinalPProductCell6_16EBankB4.lean": _emit_ebank_slice_module(56, 64, "eighth"),
        "src/Uniform2752FinalPProductCell6_16Data.lean": "\n".join(data_lines).encode("utf-8"),
    }


def format_sha256_manifest(modules):
    """Format deterministic SHA-256 manifest lines across all twelve emitted Lean modules."""
    return "".join(
        f"{sha256(modules[rel]).hexdigest()}  {rel}\n" for rel in MODULE_RELPATHS
    ).encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--root",
        type=Path,
        default=Path("."),
        help="repository root under which the twelve src/*.lean modules and data/*.sha256 are written",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="verify Receipt 6 V O G, root outputs, and committed twelve-module SHA-256 equality",
    )
    args = parser.parse_args()
    try:
        store = compute_store_6_16()
        verify_receipt_6_16(store)
        modules = emit_lean_modules_6_16(store)
        manifest = format_sha256_manifest(modules)
    except (OSError, OverflowError, ValueError) as exc:
        parser.error(str(exc))
    manifest_path = args.root / "data" / "CandidateProductCell6_16.sha256"
    if args.check:
        for rel in MODULE_RELPATHS:
            path = args.root / rel
            if not path.is_file() or path.read_bytes() != modules[rel]:
                raise SystemExit(f"mismatch in {path}")
        if not manifest_path.is_file() or manifest_path.read_bytes() != manifest:
            raise SystemExit(f"mismatch in {manifest_path}")
        return
    for rel in MODULE_RELPATHS:
        path = args.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(modules[rel])
    manifest_path.parent.mkdir(parents=True, exist_ok=True)
    manifest_path.write_bytes(manifest)


if __name__ == "__main__":
    main()
