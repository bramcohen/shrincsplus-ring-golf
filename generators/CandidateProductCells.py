"""Generate and check shared and per-cell Product CellTableC / CellTableCV2 Lean modules across all 39 remaining cells.

Covers the 39 Product cells in Band.fields after (6, 16) (u = 16 for q = 7..27 and u = 32 for
q = 9..26) against Uniform2752FinalPProductCellTableC and Uniform2752FinalPProductCellTableCV2,
targeting ~8 GB peak RAM per Lean module:
  * Shared foundation (--shared / --shared-v2):
      - src/Uniform2752FinalPProductCellCommon.lean: shared bank types (including sparse PairBank),
        eval% packed Mix.State rank banks for capN = min(q, 9) in {6, 7, 8, 9}, general-q guard
        fee evaluator, hex-packed CompactEdge unpacker, general-(q, u) rawOffers, cBank contract
        memoization and checkStepFast_to_checkStep bridge, polymorphic receiptOfCellChecks,
        polymorphic root-fiber carriers (CCell, nuCell, ZCell, hZCell), named status-(c) open
        hypothesis ScalarRootBound for q >= 9 roots k' >= 9, and CellTableC builders;
      - src/Uniform2752FinalPProductCellCommonV2.lean: unrounded rational offer mirror
        rawOffersExact / exactOffersOf, unconditional ceiling lemma rat_ceil_div_eq_ceilDiv_all,
        zero-decide roundOffers_exactOffersOf_eq and offersOK_of_receipt, and polymorphic
        CellTableCV2 constructors cellTableV2{Le8,Ge9}{Of,From}Receipt;
      - src/Uniform2752FinalPProductEBankDefs.lean, EBank01..16.lean, EBank.lean: final rank scans
        and checked proposals for all 234 active groups across shapes {0, 1, 2, 4, 5} (k <= 8,
        m <= 4: 5,138 edges), 128 eval% sub-banks, and sharedEBank_eq (~6.9 GB peak).
  * Shared per-load guard banks (--gbanks Q ...):
      - src/Uniform2752FinalPProductGBankQ{q}{Defs,A,B}.lean and, for q >= 9, Guard.lean.
  * Per-cell packages:
      - q <= 8 (batch a46: 7_16, 8_16): 5-module CellTableC package (Defs, StepA, StepB, StepC,
        Data) plus additive zero-decide V2 wrapper Uniform2752FinalPProductCell{q}_{u}V2.lean;
      - q >= 9: 33 C1 cells share one guard per load and compute radii from valT.
        Width 32 reuses the width-16 banks above block 4. The other four cells
        retain the original 16-module CellTableCV2 package (Defs, StepA [j=0..2],
        StepB1/B1b/B2a/B2 [quarters of j=3 cBank + step_block_3], StepC1/C [j=4, j=5],
        StepD1/D [j=6, j=7], StepE1/E [j=8, j=9], StepF1/F [halves of j=10 cBank + step_block_10],
        StepG [gBankQ_eq + radBank_eq + wf + guard], Data), using depth-12 NatBank O(1) radBank
        lookups across all k <= 8, m <= q - k, <=64-state step_fast slices, and <=248k shifts per
        module (< 11 GB RAM across all q = 9..27).
"""
import argparse
from collections import defaultdict
from fractions import Fraction
from functools import cache
from hashlib import sha256
from math import comb
from pathlib import Path

from . import CandidateOrdinaryTables as ord_tables
from . import CandidatePinnedBounds as pinned
from . import CandidateProduct as product
from . import CandidateProductRows as product_rows
from . import CompactCell as compact_cell

ALL_SHAPES = (0, 1, 2, 4, 5)
REMAINING_CELLS = tuple(sorted(c for c in ord_tables.PRODUCT if c != (6, 16)))
STRIDE = 144
POS_LANES = product.LANES - 1
PAD_HI_SLOTS = 20
PAD_TOTAL_SLOTS = 4 + POS_LANES + PAD_HI_SLOTS  # 72 slots
SLOT_MASK = (1 << STRIDE) - 1
PANEL_ONES = sum(1 << (STRIDE * i) for i in range(POS_LANES))
PANEL_MASK = (1 << (STRIDE * POS_LANES)) - 1
OUT_PANEL_MASK = ((1 << (STRIDE - 68)) - 1) * PANEL_ONES
ROUND_68 = ((1 << 68) - 1) * PANEL_ONES
PAD_LO_ONES = sum(1 << (STRIDE * i) for i in range(4))
PAD_HI_ONES = sum(1 << (STRIDE * i) for i in range(PAD_HI_SLOTS))
MASK_60 = (1 << 60) - 1
MAX_CONTRACT_SHIFTS_PER_SUB = 5500
MAX_STEP_TERMS_PER_SLICE = 1200
MAX_STEP_STATES_PER_SLICE = 64
WF_STATES_PER_SLICE = 100
GUARD_STATES_PER_SLICE = 32

BATCH_SPECS = {
    "a46": {
        "shared": True,
        "shared_v2": False,
        "v2_upgrades": (),
        "gbanks": (7, 8),
        "cells": ((7, 16), (8, 16)),
        "v2_cells": False,
    },
    "a47": {
        "shared": False,
        "shared_v2": True,
        "v2_upgrades": ((7, 16), (8, 16)),
        "gbanks": (9, 10, 11),
        "cells": ((9, 16), (9, 32), (10, 16), (10, 32), (11, 16), (11, 32)),
        "v2_cells": True,
    },
    "a48": {
        "shared": False,
        "shared_v2": False,
        "v2_upgrades": (),
        "gbanks": (12, 13, 14),
        "cells": ((12, 16), (12, 32), (13, 16), (13, 32), (14, 16), (14, 32)),
        "v2_cells": True,
    },
    "a49": {
        "shared": False,
        "shared_v2": False,
        "v2_upgrades": (),
        "gbanks": (15, 16, 17),
        "cells": ((15, 16), (15, 32), (16, 16), (16, 32), (17, 16), (17, 32)),
        "v2_cells": True,
    },
    "a50": {
        "shared": False,
        "shared_v2": False,
        "v2_upgrades": (),
        "gbanks": (18, 19, 20),
        "cells": ((18, 16), (18, 32), (19, 16), (19, 32), (20, 16), (20, 32)),
        "v2_cells": True,
    },
    "a51": {
        "shared": False,
        "shared_v2": False,
        "v2_upgrades": (),
        "gbanks": (21, 22, 23),
        "cells": ((21, 16), (21, 32), (22, 16), (22, 32), (23, 16), (23, 32)),
        "v2_cells": True,
    },
    "a52": {
        "shared": False,
        "shared_v2": False,
        "v2_upgrades": (),
        "gbanks": (24, 25, 26, 27),
        "cells": ((24, 16), (24, 32), (25, 16), (25, 32), (26, 16), (26, 32), (27, 16)),
        "v2_cells": True,
    },
}

REFRESH_SPECS = {
    "a47r": {
        "shared": False,
        "shared_v2": False,
        "v2_upgrades": (),
        "gbanks": (),
        "cells": ((7, 16), (8, 16), (9, 16), (9, 32), (10, 16), (10, 32), (11, 16), (11, 32)),
        "v2_cells": False,
    },
}

ACTIVE_BATCHES = ("a46", "a47", "a48", "a49", "a50", "a51", "a52")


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


@cache
def build_shared_shape_tables():
    """Build survivor rows and k <= 8, m <= 4 rank rows across all shapes {0, 1, 2, 4, 5}."""
    survivors = {}
    edge_groups = defaultdict(list)
    for sh in ALL_SHAPES:
        sc, rk = product_rows.tables(sh)
        for key, row in sc.items():
            survivors[sh, *key] = row
        for (role, k, m, a, b), weights in sorted(rk.items()):
            if any(w < 0 for w in weights):
                raise ValueError(f"negative rank weight at {(sh, role, k, m, a, b)}")
            edge_groups[sh, role, k, m].append((a, b, tuple(weights)))
    for group in edge_groups.values():
        packs = encode_group_packs(group)
        if decode_group_packs(packs) != group:
            raise ValueError("packed Nat edge group round-trip failed")
    return survivors, dict(sorted(edge_groups.items()))


@cache
def _packed_shared_edges():
    """Pack shared edge groups once for pinned.product_cell_fee_and_mean."""
    _, edges = build_shared_shape_tables()
    packed = defaultdict(list)
    for (sh, role, k, m), group in edges.items():
        for a, b, wts in group:
            shifts = [(idx - 1, w) for idx, w in enumerate(wts) if idx and w]
            packed[sh, role, k, m].append((a, b, sum(wts), wts[0], shifts))
    return packed


@cache
def expected_cell_output(q, u):
    """Exact expected (F, M0) pair for cell (q, u) from CandidatePinnedBounds."""
    survivors, _ = build_shared_shape_tables()
    return pinned.product_cell_fee_and_mean(q, u, survivors, _packed_shared_edges())


def gen_states_for_cap(cap_n):
    """All Mix.State tuples with count <= cap_n in exact Mix.rank cap_n order."""
    states = [
        (k, x, y, h, w)
        for k in range(cap_n + 1)
        for x in range(cap_n + 1 - k)
        for y in range(cap_n + 1 - k - x)
        for h in range(cap_n + 1 - k - x - y)
        for w in range(cap_n + 1 - k - x - y - h)
    ]
    if [mix_rank(cap_n, s) for s in states] != list(range(comb(cap_n + 5, 5))):
        raise ValueError(f"genStates({cap_n}) order mismatch against Mix.rank")
    return states


def shift_mask3_for_cell(q, u):
    """4-bit mask of block-3 quota shifts occurring across seen = 0..q."""
    mask = 0
    for seen in range(q + 1):
        for sh, wt in enumerate(product.quota(q, u, seen)):
            if wt:
                mask |= 1 << sh
    return mask


def active_contract(q, cap_n, shift_mask3, j, k, x, y, m, role, older, shift):
    """Exact mirror of Lean activeContractB."""
    if not (
        k <= min(q, 8)
        and m <= 4
        and k + m <= 8
        and k + x + y + m + older <= cap_n
        and role < 3
        and (m != 0 or role == 0)
    ):
        return False
    if j == 3:
        if not (shift < 4 and ((shift_mask3 >> shift) & 1) == 1):
            return False
    else:
        if shift != 0:
            return False
    if j == 0:
        return 1 <= k and x == 0 and y == 0 and m == 0 and role == 0 and older == 0
    if j == 1:
        return older == 0 and role == 0
    if j == 2:
        return role != 1
    if 3 <= j <= 9:
        return older == 0 or older == cap_n - k - x - y - m
    return True


def contract_depth(cap_n, j):
    """Exact mirror of Lean contractDepth."""
    if j == 3:
        return 14 if cap_n <= 7 else 15
    return 12 if cap_n <= 8 else 13


def contract_idx(cap_n, j, k, x, y, m, role, older, shift):
    """Exact mirror of Lean contractIdx."""
    base = mix_rank(cap_n, (k, x, y, m, older)) * 3 + role
    return base * 4 + shift if j == 3 else base


@cache
def cached_guard_table(q):
    """Exact 49-lane guard fee inputs for load q (shared between u = 16 and u = 32)."""
    return {k: pinned.guard_fee_inputs(q, k) for k in range(min(q, 8) + 1)}


def compute_cell_emit_spec(q, u, survivors=None, edge_groups=None):
    """Fast exact cell parameter & offer-term spec for deterministic Lean module emission."""
    if (q, u) not in ord_tables.PRODUCT:
        raise ValueError(f"({q}, {u}) is not a Product cell")
    if survivors is None or edge_groups is None:
        survivors, edge_groups = build_shared_shape_tables()
    cap_n = min(q, 9)
    gen_states = gen_states_for_cap(cap_n)
    supp_by_j = {j: [s for s in gen_states if supported(q, j, s)] for j in range(12)}
    values, radius = product.scalar(q, u, survivors)
    shift_mask3 = shift_mask3_for_cell(q, u)
    o_terms = {}
    for j in range(11):
        for s in supp_by_j[j]:
            k, x, y, h, w = s
            _, terms = product.offers(q, u, j, k, x, y, h, w, radius)
            o_terms[j, s] = tuple(terms)
    return {
        "q": q,
        "u": u,
        "cap_n": cap_n,
        "shift_mask3": shift_mask3,
        "all_states": gen_states,
        "supp_by_j": supp_by_j,
        "scalar0": tuple(values[0]),
        "radius": radius,
        "edge_groups": edge_groups,
        "O_terms": o_terms,
    }


def compute_cell_store(q, u, survivors=None, edge_groups=None):
    """Compute and verify full (V, O, G, scalar0) on all Supported q j s states."""
    if (q, u) not in ord_tables.PRODUCT:
        raise ValueError(f"({q}, {u}) is not a Product cell")
    if survivors is None or edge_groups is None:
        survivors, edge_groups = build_shared_shape_tables()

    cap_n = min(q, 9)
    gen_states = gen_states_for_cap(cap_n)
    supp_by_j = {j: [s for s in gen_states if supported(q, j, s)] for j in range(12)}
    values, radius = product.scalar(q, u, survivors)
    guard_table = cached_guard_table(q)
    shift_mask3 = shift_mask3_for_cell(q, u)

    v_page = {}
    v_pad = {}
    g_num = {}
    g_den = {}
    o_pay = {}
    o_terms = {}
    o_items = {}
    step_top = {}
    step_panel = {}

    for s in supp_by_j[11]:
        k, x, y, h, w = s
        n = q - k - x - y - h
        dist = product.arrivals(h, w, n - w, True)
        den = (1 << 204) * ((2048 * 39) ** (n + h))
        nums = tuple(sum(a * b for a, b in zip(dist, lane)) for lane in guard_table[k])
        g_den[s] = den
        g_num[s] = nums
        lanes = tuple(-(-num // den) for num in nums)
        v_page[11, s] = lanes
        panel = sum(lanes[r] << (STRIDE * (r - 1)) for r in range(1, product.LANES))
        v_pad[11, s] = pad_panel_72(lanes[0], panel)

    for j in range(10, -1, -1):
        sh, _ = product.block(j, u)
        contract_cache = {}
        for s in supp_by_j[j]:
            k, x, y, h, w = s
            pay, terms = product.offers(q, u, j, k, x, y, h, w, radius)
            o_pay[j, s] = pay
            o_terms[j, s] = tuple(terms)
            items = []
            acc_top = pay
            acc_panel = pay * PANEL_ONES
            for m, role, older, shift, wt in terms:
                if not active_contract(q, cap_n, shift_mask3, j, k, x, y, m, role, older, shift):
                    raise ValueError(
                        f"offer term outside activeContractB at q={q}, u={u}, j={j}, s={s}, "
                        f"term={(m, role, older, shift, wt)}"
                    )
                c_idx = contract_idx(cap_n, j, k, x, y, m, role, older, shift)
                if c_idx >= (1 << contract_depth(cap_n, j)):
                    raise ValueError(f"contractIdx overflow at q={q}, u={u}, j={j}: {c_idx}")
                grp = edge_groups.get((sh, role, k, m), [])
                succ = []
                for a, b, wts in grp:
                    ns = (k + m - a - b, y + b, a, x, older)
                    if not supported(q, j + 1, ns):
                        raise ValueError(f"unsupported successor {ns} at q={q}, u={u}, j={j}, s={s}")
                    succ.append((ns, wts))
                items.append((wt, shift, tuple(succ)))

                ck = (k, x, y, m, role, older, shift)
                c_pair = contract_cache.get(ck)
                if c_pair is None:
                    ctop = cpanel = 0
                    for ns, wts in succ:
                        ntop = v_page[j + 1, ns][0]
                        npad = v_pad[j + 1, ns]
                        sh_top = 0
                        sh_panel = 0
                        for idx in range(1, 21):
                            if wts[idx]:
                                s_idx = idx - 1
                                sh_top += wts[idx] * ntop
                                sh_panel += wts[idx] * ((npad >> (STRIDE * (s_idx + shift))) & PANEL_MASK)
                        ctop += wts[0] * ntop + sh_top
                        cpanel += wts[0] * ntop * PANEL_ONES + sh_panel
                    c_pair = (ctop, cpanel)
                    contract_cache[ck] = c_pair
                acc_top += wt * c_pair[0]
                acc_panel += wt * c_pair[1]

            o_items[j, s] = tuple(items)
            if acc_top + (1 << 68) > (1 << STRIDE):
                raise OverflowError(f"144-bit SIMD overflow at q={q}, u={u}, j={j}, s={s}")
            step_top[j, s] = acc_top
            step_panel[j, s] = acc_panel
            out_top = -(-acc_top >> 68)
            out_panel = ((acc_panel + ROUND_68) >> 68) & OUT_PANEL_MASK
            lanes = (out_top,) + tuple((out_panel >> (STRIDE * (r - 1))) & SLOT_MASK for r in range(1, 49))
            v_page[j, s] = lanes
            v_pad[j, s] = pad_panel_72(out_top, out_panel)

    return {
        "q": q,
        "u": u,
        "cap_n": cap_n,
        "shift_mask3": shift_mask3,
        "all_states": gen_states,
        "supp_by_j": supp_by_j,
        "scalar0": tuple(values[0]),
        "radius": radius,
        "guard_table": guard_table,
        "edge_groups": edge_groups,
        "V": v_page,
        "V_pad": v_pad,
        "G_num": g_num,
        "G_den": g_den,
        "O_pay": o_pay,
        "O_terms": o_terms,
        "O_items": o_items,
        "step_top": step_top,
        "step_panel": step_panel,
    }


def emitted_rad_table(store):
    """Exact (j, k, m) -> value reference before replacing literal radii by C1 synthesis."""
    out = {}
    for (j, k, m), val in sorted(store["radius"].items()):
        if j <= 10 and k <= 8 and val:
            if m >= 32:
                raise ValueError(f"m={m} >= 32 out of radBank range at ({j}, {k}, {m})")
            out[j, k, m] = val
    return out


def discarded_rad_queries(store):
    """All (j, k, m) triples queried on discarded terms by rawOffers/rawOffersExact across Supported states."""
    q = store["q"]
    u = store["u"]
    supp_by_j = store["supp_by_j"]
    radius = store["radius"]
    queried = {}
    for j in range(11):
        if j == 0:
            a_num, a_den = 0, 1
        elif j <= 2:
            a_num, a_den = u, u - 1
        elif j == 3:
            a_num, a_den = 2 * (u - 1) + 1, 2 * (u - 1)
        elif j == 4:
            a_num, a_den = 32 * (u - 1) + 1, 32 * (u - 1)
        else:
            a_num, a_den = 1, 1
        for s in supp_by_j[j]:
            k, x, y, h, w = s
            n = q - k - x - y - h
            sel = [1]
            for _ in range(w):
                sel = [a + 2 * b for a, b in zip(sel + [0], [0] + sel)]
            for _ in range(n - w):
                sel = [a_den * a + a_num * b for a, b in zip(sel + [0], [0] + sel)]
            for t, z in enumerate(sel):
                if z == 0:
                    continue
                for l in range(h + 1):
                    m = t + l
                    if k + m > 8 or m > 4 or q - n + t > 9:
                        queried[j, k, m] = radius.get((j, k, m), 0)
    return queried


def verify_cell_receipt(store, full_unpacked=False, rad_override=None):
    """Verify Receipt q V O G, pure-Nat offer/guard mirror equality (against exact emitted rad), and (F, M0)."""
    q = store["q"]
    u = store["u"]
    cap_n = store["cap_n"]
    supp_by_j = store["supp_by_j"]
    v_page = store["V"]
    v_pad = store["V_pad"]
    g_num = store["G_num"]
    g_den = store["G_den"]
    o_pay = store["O_pay"]
    o_items = store["O_items"]
    step_top = store["step_top"]
    step_panel = store["step_panel"]
    radius = store["radius"]
    emitted_rad = emitted_rad_table(store) if rad_override is None else rad_override

    # 1. Verify pure-Nat Lean rawOffers mirror (using exact emitted_rad!) matches O_pay and O_terms.
    quota_cache = {seen: product.quota(q, u, seen) for seen in range(q + 1)}
    for j in range(11):
        if j == 0:
            a_num, a_den = 0, 1
        elif j <= 2:
            a_num, a_den = u, u - 1
        elif j == 3:
            a_num, a_den = 2 * (u - 1) + 1, 2 * (u - 1)
        elif j == 4:
            a_num, a_den = 32 * (u - 1) + 1, 32 * (u - 1)
        else:
            a_num, a_den = 1, 1
        prec = 40 + 12 * (10 - j) + 80
        for s in supp_by_j[j]:
            k, x, y, h, w = s
            n = q - k - x - y - h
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
                    if k + m > 8 or m > 4 or q - n + t > 9:
                        rad_val = emitted_rad.get((j, k, m), 0)
                        exp_rad = radius.get((j, k, m), 0)
                        if rad_val != exp_rad:
                            raise ValueError(
                                f"emitted rad table mismatch on discarded term at q={q}, u={u}, "
                                f"j={j}, k={k}, m={m}: emitted {rad_val} != expected {exp_rad}"
                            )
                        drop_num += (
                            z * comb(h, l) * (4 ** l) * (111 ** rem) * (100 ** (h - rem)) * rad_val
                        )
                    else:
                        if t == 1 and l == 0:
                            raw = [(0, (n - w) * a_num * 40, a_den * 39), (1, w * a_num * 40, a_den * 39)]
                        else:
                            mult = 4 ** l if l >= 2 else 1
                            raw = [(2 if l == 1 else 0, z * comb(h, l) * (40 ** m) * mult, sel_den * (39 ** m))]
                        max_w = cap_n - k - x - y - m
                        if 3 <= j <= 9 and 0 < rem < max_w:
                            chord = [(0, max_w - rem, max_w), (max_w, rem, max_w)]
                        else:
                            chord = [(rem, 1, 1)]
                        if j == 3:
                            mix = [
                                (sh, qwt.numerator, qwt.denominator)
                                for sh, qwt in enumerate(quota_cache[min(q, q - n + w + t)])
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
                                    wt_num = (w_n * s_n * p_n) << 20
                                    wt_den = w_d * s_d * p_d
                                    if wt_num <= 0 or wt_den <= 0:
                                        raise ValueError(
                                            f"non-positive ExactOffers weight at q={q}, u={u}, j={j}, s={s}"
                                        )
                                    wt = (wt_num + wt_den - 1) // wt_den
                                    sim_terms.append((m, role, older, shift, wt))
            pay_num = drop_num * (40 ** n) * (111 ** (2 * (x + y)))
            pay_den = sel_den * (100 ** h) * (39 ** n) * (100 ** (2 * (x + y))) * (1 << (244 - prec))
            if pay_den <= 0:
                raise ValueError(f"non-positive ExactOffers payDen at q={q}, u={u}, j={j}, s={s}")
            sim_pay = (pay_num + pay_den - 1) // pay_den
            if sim_pay != o_pay[j, s] or tuple(sim_terms) != store["O_terms"][j, s]:
                raise ValueError(f"Lean rawOffers mismatch at q={q}, u={u}, j={j}, s={s}")

    # 2. Verify Receipt obligations (nz, anti, 72-slot pad, last, step) on every Supported state.
    clamp_table = {
        (shift, nu): tuple(clamp_lane(r, (nu + 1) - 5 + shift) for r in range(49))
        for shift in range(5)
        for nu in range(20)
    }
    for j in range(12):
        succ_lanes_cache = {}
        for s in supp_by_j[j]:
            v = v_page[j, s]
            if any(x < 0 or x >= (1 << STRIDE) for x in v):
                raise ValueError(f"144-bit bound failed at q={q}, u={u}, j={j}, s={s}")
            for r in range(48):
                if v[r + 1] > v[r]:
                    raise ValueError(f"Receipt.anti failed at q={q}, u={u}, j={j}, s={s}, r={r}")
            if full_unpacked:
                pad = v_pad[j, s]
                for slot_k in range(PAD_TOTAL_SLOTS):
                    got = (pad >> (STRIDE * slot_k)) & SLOT_MASK
                    exp = v[0] if slot_k < 4 else v[min(48, slot_k - 3)]
                    if got != exp:
                        raise ValueError(f"72-slot pad mismatch at q={q}, u={u}, j={j}, s={s}, k={slot_k}")
            if j == 11:
                for r in range(49):
                    if g_num[s][r] > v[r] * g_den[s]:
                        raise ValueError(f"Receipt.last failed at q={q}, u={u}, s={s}, r={r}")
            elif not full_unpacked:
                s_top = step_top[j, s]
                s_pan = step_panel[j, s]
                if s_top + (1 << 68) > (1 << STRIDE) or s_top > (1 << 68) * v[0]:
                    raise ValueError(f"Receipt.step lane 0 failed at q={q}, u={u}, j={j}, s={s}")
                for r in range(1, 49):
                    lane_sum = (s_pan >> (STRIDE * (r - 1))) & SLOT_MASK
                    if lane_sum > (1 << 68) * v[r]:
                        raise ValueError(f"Receipt.step failed at q={q}, u={u}, j={j}, s={s}, r={r}")
            else:
                pay = o_pay[j, s]
                step_sums = [pay] * 49
                for (m, role, older, shift, _wt_t), (wt, _sh2, succ) in zip(
                    store["O_terms"][j, s], o_items[j, s]
                ):
                    ck = (s[0], s[1], s[2], m, role, older, shift)
                    clanes = succ_lanes_cache.get(ck)
                    if clanes is None:
                        acc_l = [0] * 49
                        for ns, wts in succ:
                            v_ns = v_page[j + 1, ns]
                            w0 = wts[0]
                            if w0:
                                base0 = w0 * v_ns[0]
                                for r in range(49):
                                    acc_l[r] += base0
                            for nu in range(20):
                                wn = wts[nu + 1]
                                if wn:
                                    cmap = clamp_table[shift, nu]
                                    for r in range(49):
                                        acc_l[r] += wn * v_ns[cmap[r]]
                        clanes = tuple(acc_l)
                        succ_lanes_cache[ck] = clanes
                    for r in range(49):
                        step_sums[r] += wt * clanes[r]
                for r in range(49):
                    step_sum = step_sums[r]
                    if step_sum + (1 << 68) > (1 << STRIDE):
                        raise ValueError(f"144-bit stepSum overflow at q={q}, u={u}, j={j}, s={s}, r={r}")
                    if step_sum > (1 << 68) * v[r]:
                        raise ValueError(f"Receipt.step failed at q={q}, u={u}, j={j}, s={s}, r={r}")

    # 3. Verify exact cell (F(q, u), M0(q, u)) matches CandidatePinnedBounds.
    rho = product.REFUND
    fee_sum = mean_sum = Fraction(0)
    scalar0 = store["scalar0"]
    for kp in range(1, q + 1):
        prob = Fraction(comb(q, kp) * ((u - 1) ** (q - kp)), u ** q)
        if kp > 8:
            fb = prob * Fraction(scalar0[kp], product.SCALE)
            mean_sum += fb
            fee_sum += fb
        else:
            sc = Fraction(1, (rho ** (q - kp)) * (1 << 172))
            v0 = v_page[0, (kp, 0, 0, 0, 0)]
            mean_sum += prob * sc * v0[0]
            root_fee = v0[16] if u == 16 else Fraction(15, 82) * v0[16] + Fraction(67, 82) * v0[17]
            fee_sum += prob * sc * root_fee

    exp_fee, exp_mean = expected_cell_output(q, u)
    if fee_sum != exp_fee or mean_sum != exp_mean:
        raise ValueError(
            f"(F, M0) mismatch at ({q}, {u}): got ({fee_sum}, {mean_sum}), expected ({exp_fee}, {exp_mean})"
        )


@cache
def emit_cell_modules_cached(q, u, v2_cell, verify=True):
    """Emit Lean module bytes for cell (q, u), freeing temporary DP store immediately (<90 MB RAM)."""
    survivors, edge_groups = build_shared_shape_tables()
    if verify:
        store = compute_cell_store(q, u, survivors, edge_groups)
        verify_cell_receipt(store, full_unpacked=False)
    else:
        store = compute_cell_emit_spec(q, u, survivors, edge_groups)
    if v2_cell or q >= 9:
        return emit_cell_modules_v2(store)
    return emit_cell_modules(store)


def _emit_join_chain(slice_names):
    """Build nested right-associated checkRange_join proof term from slice theorem names."""
    if len(slice_names) == 1:
        return slice_names[0]
    head = slice_names[0]
    rest = _emit_join_chain(slice_names[1:])
    return f"(checkRange_join (by decide) (by decide) {head} {rest})"


def _emit_bank_tree(leaf_fn, split_depth, ctor_str=".bit", base=0, stride=1):
    """Emit exact nested binary bank expression matching build recursion."""
    if split_depth == 0:
        return leaf_fn(base, stride)
    left = _emit_bank_tree(leaf_fn, split_depth - 1, ctor_str, base, 2 * stride)
    right = _emit_bank_tree(leaf_fn, split_depth - 1, ctor_str, base + stride, 2 * stride)
    return f"({ctor_str} {left} {right})"


def _emit_congr_tree(leaf_fn, comb_fn, split_depth, base=0, stride=1):
    """Emit direct congruence proof tree without rw/kabstract unfolding."""
    if split_depth == 0:
        return leaf_fn(base, stride)
    left = _emit_congr_tree(leaf_fn, comb_fn, split_depth - 1, base, 2 * stride)
    right = _emit_congr_tree(leaf_fn, comb_fn, split_depth - 1, base + stride, 2 * stride)
    return f"({comb_fn} {left} {right})"


def emit_common_module():
    """Emit src/Uniform2752FinalPProductCellCommon.lean (shared across all 39 remaining cells)."""
    means, tails = product.guard_laws()
    unit0 = product.unit_cap(745)
    base_q1 = (pinned.B_CUT / unit0) * 16 * (2 ** 44) * Fraction(1, 2 ** 16)

    lines = [
        "import Uniform2752FinalPProductCellTableC",
        "import Uniform2754ChainCompactFields",
        "import Mathlib.Tactic.Eval",
        "",
        "/-!",
        "Statement and proofs; built by the lead before landing.",
        "",
        "Generated by `python3 -B -m generators.CandidateProductCells`.",
        "",
        "Statement first. Shared definitions, `eval%` state-rank banks (`capN ∈ {6, 7, 8, 9}`),",
        "general-`q` guard fee evaluator, hex-packed `CompactEdge` unpacker, general-`(q, u)`",
        "offer generator `rawOffers`, contract-memoized `cBank` checker bridge",
        "`checkStepFast_to_checkStep`, polymorphic `Receipt` builder `receiptOfCellChecks`,",
        "polymorphic concrete root-fiber carriers `(CCell, νCell, ZCell, hZCell)`, named status-(c)",
        "open scalar root hypothesis `ScalarRootBound` (`k' ≥ 9`), and `CellTableC` builders",
        "for the 39 remaining Product cells.",
        "Namespace `Uniform2754.ChainDetailed.Product.CellCommon`.",
        "Status of pieces:",
        "* definitions and proved properties (status (a)): all shared types, evaluators, SIMD unpack",
        "  proofs, `checkRankInv6..9_ok`, `checkStepFast_to_checkStep`, `receiptOfCellChecks`,",
        "  `νCell`, `hZCell`, `scalarLane_of_bound`, and `cellTable{Le8,Ge9}{Of,From}Receipt`;",
        "* open inputs (status (c), OPEN): `Cst : Reentry.PPage` and (for `q ≥ 9` cells on roots",
        "  `k' = j.val + 1 ≥ 9`) `hscalar : ScalarRootBound k ν Z L`, plus `hfeeAt`, `M`, `rootCost`",
        "  at `CellTableC.toData`.",
        "-/",
        "set_option autoImplicit false",
        "",
        "namespace Uniform2754.ChainDetailed.Product.CellCommon",
        "",
        "set_option Elab.async false",
        "",
        "open Finset",
        "open Uniform2754.ChainCompact",
        "open Short2755.Primary.RootGame",
        "open Short2755.Primary.RateAudit",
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
        "theorem natBank_bit_eq {l₁ l₂ r₁ r₂ : NatBank} (hl : l₁ = l₂) (hr : r₁ = r₂) :",
        "    NatBank.bit l₁ r₁ = NatBank.bit l₂ r₂ := by",
        "  cases hl; cases hr; rfl",
        "",
        "inductive PairBank where",
        "  | empty : PairBank",
        "  | zero : ℕ → ℕ → PairBank",
        "  | bit : PairBank → PairBank → PairBank",
        "deriving DecidableEq, Lean.ToExpr",
        "",
        "def PairBank.get : PairBank → ℕ → ℕ × ℕ",
        "  | .empty, _ => (0, 0)",
        "  | .zero t p, _ => (t, p)",
        "  | .bit l r, n => if n % 2 = 0 then l.get (n / 2) else r.get (n / 2)",
        "",
        "def PairBank.mkLeaf (v : ℕ × ℕ) : PairBank :=",
        "  if v.1 = 0 ∧ v.2 = 0 then .empty else .zero v.1 v.2",
        "",
        "def PairBank.mkBit : PairBank → PairBank → PairBank",
        "  | .empty, .empty => .empty",
        "  | l, r => .bit l r",
        "",
        "def PairBank.build (f : ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ → PairBank",
        "  | 0, base, _ => PairBank.mkLeaf (f base)",
        "  | d + 1, base, stride =>",
        "      PairBank.mkBit",
        "        (PairBank.build f d base (2 * stride))",
        "        (PairBank.build f d (base + stride) (2 * stride))",
        "",
        "theorem pairBank_mkBit_eq {l₁ l₂ r₁ r₂ : PairBank} (hl : l₁ = l₂) (hr : r₁ = r₂) :",
        "    PairBank.mkBit l₁ r₁ = PairBank.mkBit l₂ r₂ := by",
        "  cases hl; cases hr; rfl",
        "",
        "theorem PairBank.mkLeaf_get (v : ℕ × ℕ) (n : ℕ) : (PairBank.mkLeaf v).get n = v := by",
        "  rcases v with ⟨a, b⟩",
        "  unfold PairBank.mkLeaf",
        "  dsimp only",
        "  by_cases h : a = 0 ∧ b = 0",
        "  · rw [if_pos h, h.1, h.2]; rfl",
        "  · rw [if_neg h]; rfl",
        "",
        "theorem PairBank.mkBit_get (l r : PairBank) (n : ℕ) :",
        "    (PairBank.mkBit l r).get n = if n % 2 = 0 then l.get (n / 2) else r.get (n / 2) := by",
        "  cases l <;> cases r",
        "  · dsimp only [PairBank.mkBit, PairBank.get]; split_ifs <;> rfl",
        "  all_goals rfl",
        "",
        "theorem PairBank.build_get (f : ℕ → ℕ × ℕ) :",
        "    ∀ (d base stride idx : ℕ), idx < 2 ^ d →",
        "      (PairBank.build f d base stride).get idx = f (base + idx * stride)",
        "  | 0, base, stride, idx, h => by",
        "      have h0 : idx = 0 := by omega",
        "      subst h0",
        "      simp only [PairBank.build, PairBank.mkLeaf_get, Nat.zero_mul, Nat.add_zero]",
        "  | d + 1, base, stride, idx, h => by",
        "      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring",
        "      have hdiv : idx / 2 < 2 ^ d := by omega",
        "      rw [PairBank.build, PairBank.mkBit_get]",
        "      by_cases he : idx % 2 = 0",
        "      · rw [if_pos he, PairBank.build_get f d base (2 * stride) (idx / 2) hdiv]",
        "        have hid : 2 * (idx / 2) = idx := by omega",
        "        have harg : base + (idx / 2) * (2 * stride) = base + idx * stride := by",
        "          calc base + (idx / 2) * (2 * stride)",
        "              = base + (2 * (idx / 2)) * stride := by ring",
        "            _ = base + idx * stride := by rw [hid]",
        "        rw [harg]",
        "      · rw [if_neg he, PairBank.build_get f d (base + stride) (2 * stride) (idx / 2) hdiv]",
        "        have hid : 2 * (idx / 2) + 1 = idx := by omega",
        "        have harg : (base + stride) + (idx / 2) * (2 * stride) = base + idx * stride := by",
        "          calc (base + stride) + (idx / 2) * (2 * stride)",
        "              = base + (2 * (idx / 2) + 1) * stride := by ring",
        "            _ = base + idx * stride := by rw [hid]",
        "        rw [harg]",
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
        "theorem edgeBank_bit_eq {l₁ l₂ r₁ r₂ : EdgeBank} (hl : l₁ = l₂) (hr : r₁ = r₂) :",
        "    EdgeBank.bit l₁ r₁ = EdgeBank.bit l₂ r₂ := by",
        "  cases hl; cases hr; rfl",
        "",
        "def ceilDiv (num den : ℕ) : ℕ := (num + den - 1) / den",
        "",
        "/-- Pack `s : Mix.State` (`0 ≤ k, x, y, h, w ≤ 9 < 16`) into one 20-bit `Nat` for `eval%` `NatBank`. -/",
        "def packState (s : Mix.State) : ℕ :=",
        "  (s.k <<< 16) + (s.x <<< 12) + (s.y <<< 8) + (s.h <<< 4) + s.w",
        "",
        "def unpackState (v : ℕ) : Mix.State :=",
        "  ⟨(v >>> 16) &&& 15, (v >>> 12) &&& 15, (v >>> 8) &&& 15, (v >>> 4) &&& 15, v &&& 15⟩",
        "",
        "def getState (sb : NatBank) (rnk : ℕ) : Mix.State :=",
        "  unpackState (sb.get rnk)",
        "",
        "/-- All `C(capN + 5, 5)` `Mix.State`s with `Mix.count s ≤ capN` in `Mix.rank capN` order. -/",
        "def genStates (capN : ℕ) : List Mix.State :=",
        "  (List.range (capN + 1)).flatMap fun k =>",
        "    (List.range (capN + 1 - k)).flatMap fun x =>",
        "      (List.range (capN + 1 - k - x)).flatMap fun y =>",
        "        (List.range (capN + 1 - k - x - y)).flatMap fun h =>",
        "          (List.range (capN + 1 - k - x - y - h)).map fun w =>",
        "            ⟨k, x, y, h, w⟩",
        "",
        "theorem mem_genStates (capN : ℕ) {s : Mix.State} (hc : Mix.count s ≤ capN) :",
        "    s ∈ genStates capN := by",
        "  rcases s with ⟨k, x, y, h, w⟩",
        "  simp only [Mix.count] at hc",
        "  change k + x + y + h + w ≤ capN at hc",
        "  simp only [genStates, List.mem_flatMap, List.mem_map, List.mem_range]",
        "  exact ⟨k, by omega, x, by omega, y, by omega, h, by omega, w, by omega, rfl⟩",
        "",
        "def numStates (capN : ℕ) : ℕ := Nat.choose (capN + 5) 5",
        "",
        "def stateBankDepth (capN : ℕ) : ℕ :=",
        "  if capN ≤ 6 then 9 else if capN = 7 then 10 else 11",
        "",
        "def buildStateBank (capN : ℕ) : NatBank :=",
        "  let arr := genStates capN",
        "  NatBank.build (fun idx => packState (arr.getD idx ⟨0, 0, 0, 0, 0⟩)) (stateBankDepth capN) 0 1",
        "",
        "set_option maxHeartbeats 0 in",
        "set_option maxRecDepth 1000000 in",
        "def stateByRank6 : NatBank := eval% buildStateBank 6",
        "",
        "set_option maxHeartbeats 0 in",
        "set_option maxRecDepth 1000000 in",
        "def stateByRank7 : NatBank := eval% buildStateBank 7",
        "",
        "set_option maxHeartbeats 0 in",
        "set_option maxRecDepth 1000000 in",
        "def stateByRank8 : NatBank := eval% buildStateBank 8",
        "",
        "set_option maxHeartbeats 0 in",
        "set_option maxRecDepth 1000000 in",
        "def stateByRank9 : NatBank := eval% buildStateBank 9",
        "",
        "def stateByRankOf (capN : ℕ) : NatBank :=",
        "  if capN ≤ 6 then stateByRank6",
        "  else if capN = 7 then stateByRank7",
        "  else if capN = 8 then stateByRank8",
        "  else stateByRank9",
        "",
        "def checkRankInv (capN : ℕ) (sb : NatBank) : Bool :=",
        "  (genStates capN).all fun s =>",
        "    let r := Mix.rank capN s",
        "    decide (r < numStates capN) && decide (getState sb r = s)",
        "",
        "theorem checkRankInv6_ok : checkRankInv 6 stateByRank6 = true := by decide +kernel",
        "theorem checkRankInv7_ok : checkRankInv 7 stateByRank7 = true := by decide +kernel",
        "theorem checkRankInv8_ok : checkRankInv 8 stateByRank8 = true := by decide +kernel",
        "theorem checkRankInv9_ok : checkRankInv 9 stateByRank9 = true := by decide +kernel",
        "",
        "theorem checkRankInvOf_ok (capN : ℕ) (h6 : 6 ≤ capN) (h9 : capN ≤ 9) :",
        "    checkRankInv capN (stateByRankOf capN) = true := by",
        "  have hcases : capN = 6 ∨ capN = 7 ∨ capN = 8 ∨ capN = 9 := by omega",
        "  rcases hcases with rfl | rfl | rfl | rfl",
        "  · exact checkRankInv6_ok",
        "  · exact checkRankInv7_ok",
        "  · exact checkRankInv8_ok",
        "  · exact checkRankInv9_ok",
        "",
        "theorem rank_state_inv {capN : ℕ} {sb : NatBank} (hinv : checkRankInv capN sb = true)",
        "    {s : Mix.State} (hc : Mix.count s ≤ capN) :",
        "    Mix.rank capN s < numStates capN ∧ getState sb (Mix.rank capN s) = s := by",
        "  unfold checkRankInv at hinv",
        "  rw [List.all_eq_true] at hinv",
        "  have hs := hinv s (mem_genStates capN hc)",
        "  simpa [Bool.and_eq_true, decide_eq_true_eq] using hs",
        "",
        "def supportedB (q j : ℕ) (s : Mix.State) : Bool :=",
        "  decide (j ≤ 11) && decide (s.k ≤ min q 8) && decide (Mix.count s ≤ min q 9) &&",
        "  (if j = 0 then decide (1 ≤ s.k ∧ s.x = 0 ∧ s.y = 0 ∧ s.h = 0 ∧ s.w = 0)",
        "   else if j = 1 then decide (s.h = 0 ∧ s.w = 0)",
        "   else if j = 2 then decide (s.w = 0)",
        "   else if j = 3 ∨ j = 11 then true",
        "   else decide (s.w = 0 ∨ s.w = min q 9 - s.k - s.x - s.y - s.h))",
        "",
        "theorem supportedB_iff (q j : ℕ) (s : Mix.State) :",
        "    supportedB q j s = true ↔ Supported q j s := by",
        "  unfold supportedB Supported",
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
        "/-- Exact 1,020-target guard first moments `μ_{k, t} = num / den` (`1` outside `k < 4 ∧ t < 4`). -/",
        "def guardMean : ℕ → ℕ → ℕ × ℕ",
    ]
    for (k, t), m_frac in sorted(means.items()):
        lines.append(f"  | {k}, {t} => ({m_frac.numerator}, {m_frac.denominator})")
    lines.append("  | _, _ => (1, 1)")

    lines += [
        "",
        "/-- Exact 1,020-target guard hit histograms `(hits, count)` on `{(1,0), (2,0), (1,1)}`. -/",
        "def guardHist : ℕ → ℕ → Option (ℕ × List (ℕ × ℕ))",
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
        f"def guardBase1Num : ℕ := {base_q1.numerator}",
        f"def guardBase1Den : ℕ := {base_q1.denominator}",
        "",
        "def computeGuardFee (q k t r : ℕ) : ℕ :=",
        "  let m := guardMean k t",
        "  if r = 0 ∨ k = 0 then ceilDiv (m.1 <<< 244) m.2",
        "  else",
        "    let thN := k * guardBase1Num * (1 <<< r)",
        "    let thD := q * guardBase1Den",
        "    match guardHist k t with",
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
        "def guardIdx (k t r : ℕ) : ℕ := (k * 5 + t) * 49 + r",
        "",
        "def guardFeeLeaf (q idx : ℕ) : ℕ :=",
        "  if idx ≥ (min q 8 + 1) * 245 then 0 else",
        "  let r := idx % 49",
        "  let kt := idx / 49",
        "  computeGuardFee q (kt / 5) (kt % 5) r",
        "",
        "def buildGuardFeeBank (q : ℕ) : NatBank := NatBank.build (guardFeeLeaf q) 12 0 1",
        "",
        "def arrivals (h w free : ℕ) : List ℕ :=",
        "  let rates := List.replicate h 1920 ++ List.replicate w 480 ++ List.replicate free 240",
        "  rates.foldl (fun row p =>",
        "    match row with",
        "    | [r0, r1, r2, r3, r4] =>",
        "        let q0 := 79872 - p",
        "        [q0 * r0, p * r0 + q0 * r1, p * r1 + q0 * r2, p * r2 + q0 * r3, p * r3 + 79872 * r4]",
        "    | _ => row) [1, 0, 0, 0, 0]",
        "",
        "def guardNumWith (q : ℕ) (gBank : NatBank) (s : Mix.State) (r : ℕ) : ℕ :=",
        "  let n := q - s.k - s.x - s.y - s.h",
        "  let dist := arrivals s.h s.w (n - s.w)",
        "  (List.zipWith (· * ·) dist ((List.range 5).map fun t => gBank.get (guardIdx s.k t r))).sum",
        "",
        "def guardDen (q : ℕ) (s : Mix.State) : ℕ :=",
        "  let n := q - s.k - s.x - s.y - s.h",
        "  (1 <<< 204) * 79872 ^ (n + s.h)",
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
        "def shapeCompactIdx5 (sh : ℕ) : ℕ :=",
        "  if sh = 0 then 0 else if sh = 1 then 1 else if sh = 2 then 2 else if sh = 4 then 3 else 4",
        "",
        "def shapeFromCompactIdx5 (si : ℕ) : ℕ :=",
        "  if si = 0 then 0 else if si = 1 then 1 else if si = 2 then 2 else if si = 3 then 4 else 5",
        "",
        "def groupIdx (sh role k m : ℕ) : ℕ := ((shapeCompactIdx5 sh * 3 + role) * 9 + k) * 5 + m",
        "",
        "def shapeOf (u j : ℕ) : ℕ :=",
        "  if j = 0 then 0 else if j = 1 then (if u = 16 then 1 else 2) else if j ≤ 7 then 4 else 5",
        "",
        "def alphaOf (u j : ℕ) : ℕ × ℕ :=",
        "  if j = 0 then (0, 1)",
        "  else if j ≤ 2 then (u, u - 1)",
        "  else if j = 3 then (2 * (u - 1) + 1, 2 * (u - 1))",
        "  else if j = 4 then (32 * (u - 1) + 1, 32 * (u - 1))",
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
        "def selectionNum (u j n w : ℕ) : List ℕ × ℕ :=",
        "  let ad := alphaOf u j",
        "  (polyPow (n - w) ad.2 ad.1 (polyPow w 1 2 [1]), ad.2 ^ (n - w))",
        "",
        "abbrev RawTerm := ℕ × ℕ × ℕ × ℕ × ℕ",
        "",
        "def rawOffers (q u : ℕ) (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))",
        "    (j : ℕ) (s : Mix.State) : ℕ × List RawTerm :=",
        "  let n := q - s.k - s.x - s.y - s.h",
        "  let selP := selectionNum u j n s.w",
        "  let sel := selP.1",
        "  let selDen := selP.2",
        "  let ad := alphaOf u j",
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
        "        if s.k + m > 8 ∨ m > 4 ∨ q - n + t > 9 then",
        "          let termDrop := z * Nat.choose s.h l * 4 ^ l * 111 ^ rem *",
        "            100 ^ (s.h - rem) * rad j s.k m",
        "          (da.1 + termDrop, da.2)",
        "        else",
        "          let raw : List (ℕ × ℕ × ℕ) :=",
        "            if t = 1 ∧ l = 0 then",
        "              [(0, (n - s.w) * aNum * 40, aDen * 39), (1, s.w * aNum * 40, aDen * 39)]",
        "            else",
        "              let mult := if l ≥ 2 then 4 ^ l else 1",
        "              [(if l = 1 then 2 else 0, z * Nat.choose s.h l * 40 ^ m * mult, selDen * 39 ^ m)]",
        "          let maxW := min q 9 - s.k - s.x - s.y - m",
        "          let chord : List (ℕ × ℕ × ℕ) :=",
        "            if 3 ≤ j ∧ j ≤ 9 ∧ 0 < rem ∧ rem < maxW then",
        "              [(0, maxW - rem, maxW), (maxW, rem, maxW)]",
        "            else [(rem, 1, 1)]",
        "          let mix : List (ℕ × ℕ × ℕ) :=",
        "            if j = 3 then quota (min q (q - n + s.w + t)) else [(0, 1, 1)]",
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
        "def pairLane (tp : ℕ × ℕ) (r : ℕ) : ℕ :=",
        "  if r = 0 then tp.1 else fieldAt 144 tp.2 (r + 3)",
        "",
        "def readBankLane (capN : ℕ) (b : PairBank) (s : Mix.State) (r : ℕ) : ℕ :=",
        "  pairLane (b.get (Mix.rank capN s)) r",
        "",
        "def buildGuardBank (q capN : ℕ) (sBank gBank : NatBank) (pLo pHi : ℕ) : PairBank :=",
        "  PairBank.build (fun idx =>",
        "    if idx ≥ numStates capN then (0, 0) else",
        "    let s := getState sBank idx",
        "    if !supportedB q 11 s then (0, 0) else",
        "    let den := guardDen q s",
        "    let top := ceilDiv (guardNumWith q gBank s 0) den",
        "    let panel := (List.range 48).foldl (fun acc i =>",
        "      acc + (ceilDiv (guardNumWith q gBank s (i + 1)) den <<< (144 * i))) 0",
        "    (top, padPanel pLo pHi top panel)) (stateBankDepth capN) 0 1",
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
        "def edgesAcc (capN : ℕ) (nextBank : PairBank) (pOnes pMask : ℕ)",
        "    (k x y m older shift : ℕ) : List CompactEdge → ℕ × ℕ",
        "  | [] => (0, 0)",
        "  | e :: rest =>",
        "      let ns := nextStateKXY k x y m older e",
        "      let r := edgesAcc capN nextBank pOnes pMask k x y m older shift rest",
        "      canonNat (Mix.rank capN ns) fun rnk =>",
        "        let np := nextBank.get rnk",
        "        let sh := shiftsAcc np.1 np.2 pMask shift e.shifts",
        "        ((e.flatW * np.1 + sh.1) + r.1, (e.flatW * np.1 * pOnes + sh.2) + r.2)",
        "",
        "def termsAcc (capN : ℕ) (eBank : EdgeBank) (nextBank : PairBank)",
        "    (pOnes pMask sh : ℕ) (s : Mix.State) : List RawTerm → ℕ × ℕ",
        "  | [] => (0, 0)",
        "  | tm :: rest =>",
        "      let r := termsAcc capN eBank nextBank pOnes pMask sh s rest",
        "      canonNat tm.1 fun m =>",
        "      canonNat tm.2.1 fun role =>",
        "      canonNat tm.2.2.1 fun older =>",
        "      canonNat tm.2.2.2.1 fun shift =>",
        "      canonNat (groupIdx sh role s.k m) fun gIdx =>",
        "        let c := edgesAcc capN nextBank pOnes pMask s.k s.x s.y m older shift (eBank.get gIdx)",
        "        (tm.2.2.2.2 * c.1 + r.1, tm.2.2.2.2 * c.2 + r.2)",
        "",
        "def stepAcc (q u capN : ℕ) (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))",
        "    (eBank : EdgeBank) (pOnes pMask : ℕ) (j : ℕ) (nextBank : PairBank)",
        "    (s : Mix.State) : ℕ × ℕ :=",
        "  let sh := shapeOf u j",
        "  let ro := rawOffers q u rad quota j s",
        "  let t := termsAcc capN eBank nextBank pOnes pMask sh s ro.2",
        "  (ro.1 + t.1, ro.1 * pOnes + t.2)",
        "",
        "def contractDepth (capN j : ℕ) : ℕ :=",
        "  if j = 3 then",
        "    if capN ≤ 7 then 14 else 15",
        "  else",
        "    if capN ≤ 8 then 12 else 13",
        "",
        "def contractIdx (capN j k x y m role older shift : ℕ) : ℕ :=",
        "  let base := Mix.rank capN ⟨k, x, y, m, older⟩ * 3 + role",
        "  if j = 3 then base * 4 + shift else base",
        "",
        "def activeContractCoreB (q capN j k x y m role older : ℕ) : Bool :=",
        "  decide (k ≤ min q 8) && decide (m ≤ 4) && decide (k + m ≤ 8) &&",
        "  decide (k + x + y + m + older ≤ capN) && decide (role < 3) &&",
        "  decide (m ≠ 0 ∨ role = 0) &&",
        "  (if j = 0 then decide (1 ≤ k ∧ x = 0 ∧ y = 0 ∧ m = 0 ∧ role = 0 ∧ older = 0)",
        "   else if j = 1 then decide (older = 0 ∧ role = 0)",
        "   else if j = 2 then decide (role ≠ 1)",
        "   else if 3 ≤ j ∧ j ≤ 9 then decide (older = 0 ∨ older = capN - k - x - y - m)",
        "   else true)",
        "",
        "def activeShiftB (shiftMask3 j shift : ℕ) : Bool :=",
        "  if j = 3 then decide (shift < 4) && decide (((shiftMask3 >>> shift) &&& 1) = 1)",
        "  else decide (shift = 0)",
        "",
        "def contractLeaf (q u capN shiftMask3 j : ℕ) (sBank : NatBank) (eBank : EdgeBank)",
        "    (pOnes pMask : ℕ) (nextBank : PairBank) (cIdx : ℕ) : ℕ × ℕ :=",
        "  let shift := if j = 3 then cIdx % 4 else 0",
        "  let qr := if j = 3 then cIdx / 4 else cIdx",
        "  let role := qr % 3",
        "  let r5 := qr / 3",
        "  if r5 ≥ numStates capN then (0, 0) else",
        "  let cs := getState sBank r5",
        "  if !(activeContractCoreB q capN j cs.k cs.x cs.y cs.h role cs.w &&",
        "       activeShiftB shiftMask3 j shift) then (0, 0) else",
        "  edgesAcc capN nextBank pOnes pMask cs.k cs.x cs.y cs.h cs.w shift",
        "    (eBank.get (groupIdx (shapeOf u j) role cs.k cs.h))",
        "",
        "def buildContractBank (q u capN shiftMask3 j : ℕ) (sBank : NatBank) (eBank : EdgeBank)",
        "    (pOnes pMask : ℕ) (nextBank : PairBank) : PairBank :=",
        "  PairBank.build (contractLeaf q u capN shiftMask3 j sBank eBank pOnes pMask nextBank)",
        "    (contractDepth capN j) 0 1",
        "",
        "def termsAccFast (capN j : ℕ) (cBank : PairBank) (s : Mix.State) : List RawTerm → ℕ × ℕ",
        "  | [] => (0, 0)",
        "  | tm :: rest =>",
        "      let r := termsAccFast capN j cBank s rest",
        "      canonNat (contractIdx capN j s.k s.x s.y tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1) fun cIdx =>",
        "        let c := cBank.get cIdx",
        "        (tm.2.2.2.2 * c.1 + r.1, tm.2.2.2.2 * c.2 + r.2)",
        "",
        "def stepAccFast (q u capN : ℕ) (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))",
        "    (pOnes : ℕ) (j : ℕ) (cBank : PairBank) (s : Mix.State) : ℕ × ℕ :=",
        "  let ro := rawOffers q u rad quota j s",
        "  let t := termsAccFast capN j cBank s ro.2",
        "  (ro.1 + t.1, ro.1 * pOnes + t.2)",
        "",
        "def buildStepBankFast (q u capN shiftMask3 : ℕ)",
        "    (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))",
        "    (sBank : NatBank) (eBank : EdgeBank)",
        "    (pOnes pMask outMask rnd68 pLo pHi : ℕ) (j : ℕ) (nextBank : PairBank) : PairBank :=",
        "  let cBank := buildContractBank q u capN shiftMask3 j sBank eBank pOnes pMask nextBank",
        "  PairBank.build (fun idx =>",
        "    if idx ≥ numStates capN then (0, 0) else",
        "    let s := getState sBank idx",
        "    if !supportedB q j s then (0, 0) else",
        "    let ap := stepAccFast q u capN rad quota pOnes j cBank s",
        "    let outTop := (ap.1 + (1 <<< 68) - 1) >>> 68",
        "    let outPanel := ((ap.2 + rnd68) >>> 68) &&& outMask",
        "    (outTop, padPanel pLo pHi outTop outPanel)) (stateBankDepth capN) 0 1",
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
        "theorem checkRange_of_forall {n : ℕ} {p : ℕ → Bool} (h : ∀ r < n, p r = true) :",
        "    checkRange 0 n p = true := by",
        "  unfold checkRange",
        "  rw [List.all_eq_true]",
        "  intro r hr",
        "  have hrlt : r < n := by have := List.mem_range.mp hr; omega",
        "  simpa only [Nat.zero_add] using h r hrlt",
        "",
        "def checkWellFormedAt (q : ℕ) (sBank : NatBank) (j : ℕ) (b : PairBank) (rnk : ℕ) : Bool :=",
        "  let s := getState sBank rnk",
        "  if supportedB q j s then",
        "    let tp := b.get rnk",
        "    decide (tp.1 < R144) &&",
        "    (List.range 48).all (fun i =>",
        "      decide (pairLane tp (i + 1) ≤ pairLane tp i)) &&",
        "    (List.range 72).all (fun k =>",
        "      decide (fieldAt 144 tp.2 k =",
        "        pairLane tp (if k < 4 then 0 else min 48 (k - 3))))",
        "  else true",
        "",
        "def checkGuardAt (q : ℕ) (sBank gBank : NatBank) (b11 : PairBank) (rnk : ℕ) : Bool :=",
        "  let s := getState sBank rnk",
        "  if supportedB q 11 s then",
        "    let den := guardDen q s",
        "    let tp := b11.get rnk",
        "    (List.range 49).all fun r =>",
        "      decide (guardNumWith q gBank s r ≤ pairLane tp r * den)",
        "  else true",
        "",
        "def checkStepAt (q u capN : ℕ) (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))",
        "    (sBank : NatBank) (eBank : EdgeBank) (pOnes pMask : ℕ)",
        "    (j : ℕ) (cur next : PairBank) (rnk : ℕ) : Bool :=",
        "  let s := getState sBank rnk",
        "  if supportedB q j s then",
        "    let sh := shapeOf u j",
        "    let ro := rawOffers q u rad quota j s",
        "    let wtOk := ro.2.all fun tm =>",
        "      decide (tm.2.2.2.1 ≤ 4) &&",
        "      (eBank.get (groupIdx sh tm.2.1 s.k tm.1)).all fun e =>",
        "        supportedB q (j + 1) (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e) &&",
        "        e.shifts.all fun p => decide (p.1 < 20)",
        "    let ap := stepAcc q u capN rad quota eBank pOnes pMask j next s",
        "    let tp := cur.get rnk",
        "    wtOk && decide (ap.1 < R144) &&",
        "    decide (ap.1 ≤ 2 ^ 68 * pairLane tp 0) &&",
        "    (List.range 48).all fun i =>",
        "      decide (fieldAt 144 ap.2 i ≤ 2 ^ 68 * pairLane tp (i + 1))",
        "  else true",
        "",
        "def checkContractMeta (q u capN j : ℕ) (sBank : NatBank) (eBank : EdgeBank) (qr : ℕ) : Bool :=",
        "  let role := qr % 3",
        "  let r5 := qr / 3",
        "  if r5 ≥ numStates capN then true else",
        "  let cs := getState sBank r5",
        "  if activeContractCoreB q capN j cs.k cs.x cs.y cs.h role cs.w then",
        "    (eBank.get (groupIdx (shapeOf u j) role cs.k cs.h)).all fun e =>",
        "      supportedB q (j + 1) (nextStateKXY cs.k cs.x cs.y cs.h cs.w e) &&",
        "      e.shifts.all fun p => decide (p.1 < 20)",
        "  else true",
        "",
        "def checkTermFastOk (q capN shiftMask3 j : ℕ) (s : Mix.State) (tm : RawTerm) : Bool :=",
        "  activeContractCoreB q capN j s.k s.x s.y tm.1 tm.2.1 tm.2.2.1 &&",
        "  activeShiftB shiftMask3 j tm.2.2.2.1 &&",
        "  decide (contractIdx capN j s.k s.x s.y tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1 <",
        "    2 ^ contractDepth capN j)",
        "",
        "def checkStepFast (q u capN shiftMask3 : ℕ)",
        "    (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))",
        "    (sBank : NatBank) (pOnes : ℕ) (j : ℕ) (cBank cur : PairBank) (rnk : ℕ) : Bool :=",
        "  let s := getState sBank rnk",
        "  if supportedB q j s then",
        "    let ro := rawOffers q u rad quota j s",
        "    let wtOk := ro.2.all (checkTermFastOk q capN shiftMask3 j s)",
        "    let ap := stepAccFast q u capN rad quota pOnes j cBank s",
        "    let tp := cur.get rnk",
        "    wtOk && decide (ap.1 < R144) &&",
        "    decide (ap.1 ≤ 2 ^ 68 * pairLane tp 0) &&",
        "    (List.range 48).all fun i =>",
        "      decide (fieldAt 144 ap.2 i ≤ 2 ^ 68 * pairLane tp (i + 1))",
        "  else true",
        "",
        "theorem activeContractCoreB_bounds {q capN j k x y m role older : ℕ}",
        "    (h : activeContractCoreB q capN j k x y m role older = true) :",
        "    Mix.count ⟨k, x, y, m, older⟩ ≤ capN ∧ role < 3 := by",
        "  unfold activeContractCoreB at h",
        "  simp only [Bool.and_eq_true, decide_eq_true_eq] at h",
        "  have h4 : k + x + y + m + older ≤ capN := h.1.1.1.2",
        "  have h5 : role < 3 := h.1.1.2",
        "  exact ⟨h4, h5⟩",
        "",
        "theorem activeShiftB_bounds {shiftMask3 j shift : ℕ}",
        "    (h : activeShiftB shiftMask3 j shift = true) :",
        "    (if j = 3 then shift < 4 else shift = 0) ∧ shift ≤ 4 := by",
        "  unfold activeShiftB at h",
        "  by_cases hj3 : j = 3",
        "  · rw [if_pos hj3] at h ⊢",
        "    simp only [Bool.and_eq_true, decide_eq_true_eq] at h",
        "    exact ⟨h.1, by omega⟩",
        "  · rw [if_neg hj3] at h ⊢",
        "    simp only [decide_eq_true_eq] at h",
        "    exact ⟨h, by omega⟩",
        "",
        "theorem contractIdx_invert (capN j k x y m role older shift : ℕ)",
        "    (hrole : role < 3) (hsh : if j = 3 then shift < 4 else shift = 0) :",
        "    let cIdx := contractIdx capN j k x y m role older shift",
        "    let r5 := Mix.rank capN ⟨k, x, y, m, older⟩",
        "    (if j = 3 then cIdx % 4 else 0) = shift ∧",
        "    (if j = 3 then cIdx / 4 else cIdx) = r5 * 3 + role ∧",
        "    (r5 * 3 + role) % 3 = role ∧",
        "    (r5 * 3 + role) / 3 = r5 := by",
        "  dsimp only [contractIdx]",
        "  set r5 := Mix.rank capN ⟨k, x, y, m, older⟩",
        "  by_cases hj3 : j = 3",
        "  · simp only [if_pos hj3] at hsh ⊢",
        "    refine ⟨by omega, by omega, by omega, by omega⟩",
        "  · simp only [if_neg hj3] at hsh ⊢",
        "    refine ⟨hsh.symm, trivial, by omega, by omega⟩",
        "",
        "theorem contractLeaf_eq_edgesAcc (q u capN shiftMask3 j : ℕ)",
        "    (sBank : NatBank) (eBank : EdgeBank) (pOnes pMask : ℕ) (nextBank : PairBank)",
        "    (hinv : checkRankInv capN sBank = true)",
        "    (k x y m role older shift : ℕ)",
        "    (hact : activeContractCoreB q capN j k x y m role older = true)",
        "    (hshB : activeShiftB shiftMask3 j shift = true) :",
        "    contractLeaf q u capN shiftMask3 j sBank eBank pOnes pMask nextBank",
        "        (contractIdx capN j k x y m role older shift) =",
        "      edgesAcc capN nextBank pOnes pMask k x y m older shift",
        "        (eBank.get (groupIdx (shapeOf u j) role k m)) := by",
        "  obtain ⟨hcnt, hrole⟩ := activeContractCoreB_bounds hact",
        "  obtain ⟨hsh, _⟩ := activeShiftB_bounds hshB",
        "  obtain ⟨hr5_lt, hs_eq⟩ := rank_state_inv hinv hcnt",
        "  obtain ⟨e1, e2, e3, e4⟩ := contractIdx_invert capN j k x y m role older shift hrole hsh",
        "  unfold contractLeaf",
        "  dsimp only",
        "  rw [e1, e2, e3, e4]",
        "  have hnge : ¬ (Mix.rank capN ⟨k, x, y, m, older⟩ ≥ numStates capN) := by omega",
        "  rw [if_neg hnge, hs_eq]",
        "  dsimp only",
        "  have hnot : (!(activeContractCoreB q capN j k x y m role older &&",
        "      activeShiftB shiftMask3 j shift)) = false := by",
        "    rw [hact, hshB]; rfl",
        "  rw [hnot]",
        "  rfl",
        "",
        "theorem checkContractMeta_at (q u capN j : ℕ) (sBank : NatBank) (eBank : EdgeBank)",
        "    (hinv : checkRankInv capN sBank = true)",
        "    (hcMeta : checkRange 0 (3 * numStates capN) (checkContractMeta q u capN j sBank eBank) = true)",
        "    (k x y m role older : ℕ)",
        "    (hact : activeContractCoreB q capN j k x y m role older = true) :",
        "    ((eBank.get (groupIdx (shapeOf u j) role k m)).all fun e =>",
        "      supportedB q (j + 1) (nextStateKXY k x y m older e) &&",
        "      e.shifts.all fun p => decide (p.1 < 20)) = true := by",
        "  obtain ⟨hcnt, hrole⟩ := activeContractCoreB_bounds hact",
        "  obtain ⟨hr5_lt, hs_eq⟩ := rank_state_inv hinv hcnt",
        "  set r5 := Mix.rank capN ⟨k, x, y, m, older⟩",
        "  have hqr_lt : r5 * 3 + role < 3 * numStates capN := by omega",
        "  have h := checkRange_zero hcMeta hqr_lt",
        "  unfold checkContractMeta at h",
        "  dsimp only at h",
        "  have e3 : (r5 * 3 + role) % 3 = role := by omega",
        "  have e4 : (r5 * 3 + role) / 3 = r5 := by omega",
        "  have hnge : ¬ (r5 ≥ numStates capN) := by omega",
        "  rw [e3, e4, if_neg hnge, hs_eq] at h",
        "  dsimp only at h",
        "  rw [if_pos hact] at h",
        "  exact h",
        "",
        "theorem termsAccFast_eq_termsAcc (q u capN shiftMask3 j : ℕ)",
        "    (sBank : NatBank) (eBank : EdgeBank) (pOnes pMask : ℕ)",
        "    (cBank nextBank : PairBank)",
        "    (hinv : checkRankInv capN sBank = true)",
        "    (hcBank : cBank = buildContractBank q u capN shiftMask3 j sBank eBank pOnes pMask nextBank)",
        "    (s : Mix.State) (tms : List RawTerm)",
        "    (hok : tms.all (checkTermFastOk q capN shiftMask3 j s) = true) :",
        "    termsAccFast capN j cBank s tms =",
        "      termsAcc capN eBank nextBank pOnes pMask (shapeOf u j) s tms := by",
        "  induction tms with",
        "  | nil => rfl",
        "  | cons tm rest ih =>",
        "      rw [List.all_cons, Bool.and_eq_true] at hok",
        "      obtain ⟨htm, hrest⟩ := hok",
        "      unfold checkTermFastOk at htm",
        "      simp only [Bool.and_eq_true, decide_eq_true_eq] at htm",
        "      obtain ⟨⟨hact, hshB⟩, hidx_lt⟩ := htm",
        "      simp only [termsAccFast, termsAcc, canonNat_eq, ih hrest]",
        "      have hget : cBank.get (contractIdx capN j s.k s.x s.y tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1) =",
        "          edgesAcc capN nextBank pOnes pMask s.k s.x s.y tm.1 tm.2.2.1 tm.2.2.2.1",
        "            (eBank.get (groupIdx (shapeOf u j) tm.2.1 s.k tm.1)) := by",
        "        rw [hcBank, buildContractBank, PairBank.build_get _ _ 0 1 _ hidx_lt,",
        "          Nat.zero_add, Nat.mul_one]",
        "        exact contractLeaf_eq_edgesAcc q u capN shiftMask3 j sBank eBank pOnes pMask",
        "          nextBank hinv s.k s.x s.y tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1 hact hshB",
        "      rw [hget]",
        "",
        "theorem checkStepFast_to_checkStep (q u capN shiftMask3 : ℕ)",
        "    (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))",
        "    (sBank : NatBank) (eBank : EdgeBank) (j : ℕ) (cBank cur next : PairBank)",
        "    (hinv : checkRankInv capN sBank = true)",
        "    (hcBank : cBank = buildContractBank q u capN shiftMask3 j sBank eBank panelOnes panelMask next)",
        "    (hcMeta : checkRange 0 (3 * numStates capN) (checkContractMeta q u capN j sBank eBank) = true)",
        "    (hfast : checkRange 0 (numStates capN)",
        "      (checkStepFast q u capN shiftMask3 rad quota sBank panelOnes j cBank cur) = true) :",
        "    checkRange 0 (numStates capN)",
        "      (checkStepAt q u capN rad quota sBank eBank panelOnes panelMask j cur next) = true := by",
        "  refine checkRange_of_forall fun rnk hrnk => ?_",
        "  have hf := checkRange_zero hfast hrnk",
        "  unfold checkStepFast at hf",
        "  unfold checkStepAt",
        "  dsimp only at hf ⊢",
        "  by_cases hsb : supportedB q j (getState sBank rnk) = true",
        "  · rw [if_pos hsb] at hf ⊢",
        "    have hwt_fast : ((rawOffers q u rad quota j (getState sBank rnk)).2.all",
        "        (checkTermFastOk q capN shiftMask3 j (getState sBank rnk))) = true := by",
        "      simp only [Bool.and_eq_true] at hf",
        "      exact hf.1.1.1",
        "    have hap_eq : stepAccFast q u capN rad quota panelOnes j cBank (getState sBank rnk) =",
        "        stepAcc q u capN rad quota eBank panelOnes panelMask j next (getState sBank rnk) := by",
        "      let ro := rawOffers q u rad quota j (getState sBank rnk)",
        "      have hterms : termsAccFast capN j cBank (getState sBank rnk) ro.2 =",
        "          termsAcc capN eBank next panelOnes panelMask (shapeOf u j) (getState sBank rnk) ro.2 :=",
        "        termsAccFast_eq_termsAcc q u capN shiftMask3 j sBank eBank panelOnes panelMask",
        "          cBank next hinv hcBank _ _ hwt_fast",
        "      show (ro.1 + (termsAccFast capN j cBank (getState sBank rnk) ro.2).1,",
        "            ro.1 * panelOnes + (termsAccFast capN j cBank (getState sBank rnk) ro.2).2) =",
        "           (ro.1 + (termsAcc capN eBank next panelOnes panelMask (shapeOf u j) (getState sBank rnk) ro.2).1,",
        "            ro.1 * panelOnes + (termsAcc capN eBank next panelOnes panelMask (shapeOf u j) (getState sBank rnk) ro.2).2)",
        "      rw [hterms]",
        "    rw [hap_eq] at hf",
        "    simp only [Bool.and_eq_true] at hf ⊢",
        "    refine ⟨⟨⟨?_, hf.1.1.2⟩, hf.1.2⟩, hf.2⟩",
        "    rw [List.all_eq_true] at hwt_fast ⊢",
        "    intro tm htm",
        "    have htm_ok := hwt_fast tm htm",
        "    unfold checkTermFastOk at htm_ok",
        "    simp only [Bool.and_eq_true, decide_eq_true_eq] at htm_ok",
        "    obtain ⟨⟨hact, hshB⟩, _⟩ := htm_ok",
        "    obtain ⟨_, hsh4⟩ := activeShiftB_bounds hshB",
        "    rw [Bool.and_eq_true, decide_eq_true_eq]",
        "    exact ⟨hsh4, checkContractMeta_at q u capN j sBank eBank hinv hcMeta",
        "      (getState sBank rnk).k (getState sBank rnk).x (getState sBank rnk).y",
        "      tm.1 tm.2.1 tm.2.2.1 hact⟩",
        "  · have hnsb : supportedB q j (getState sBank rnk) = false :=",
        "      Bool.eq_false_iff.mpr hsb",
        "    rw [hnsb]; rfl",
        "",
        "/-! ### Polymorphic Symbolic Bridge to `Receipt q V O G` and `CellTableC` -/",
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
        "def vNatOf (q capN : ℕ) (bankAt : ℕ → PairBank) (j : ℕ) (s : Mix.State) (r : ℕ) : ℕ :=",
        "  if decide (j ≤ 11) && supportedB q j s && decide (r ≤ 48) then",
        "    readBankLane capN (bankAt j) s r",
        "  else 0",
        "",
        "def pageOf (q capN : ℕ) (bankAt : ℕ → PairBank) : ChainDetailed.Page :=",
        "  fun j s r => (vNatOf q capN bankAt j s r : ℚ)",
        "",
        "def mkItemOf (eBank : EdgeBank) (sh : ℕ) (s : Mix.State) (tm : RawTerm) : Item where",
        "  wt := (tm.2.2.2.2 : ℚ)",
        "  shift := tm.2.2.2.1",
        "  succ := (eBank.get (groupIdx sh tm.2.1 s.k tm.1)).map fun e =>",
        "    (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e, edgeVec e)",
        "",
        "def offersOf (q u : ℕ) (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))",
        "    (eBank : EdgeBank) : Offers where",
        "  payment j s := ((rawOffers q u rad quota j s).1 : ℚ)",
        "  items j s := (rawOffers q u rad quota j s).2.map (mkItemOf eBank (shapeOf u j) s)",
        "",
        "def guardOf (q : ℕ) (gBank : NatBank) (s : Mix.State) (r : ℕ) : ℚ :=",
        "  (guardNumWith q gBank s r : ℚ) / (guardDen q s : ℚ)",
        "",
        "theorem pageOf_eq_lane (q capN : ℕ) (bankAt : ℕ → PairBank)",
        "    {j : ℕ} (hj : j ≤ 11) {s : Mix.State} (hs : Supported q j s) {r : ℕ} (hr : r ≤ 48) :",
        "    pageOf q capN bankAt j s r = (readBankLane capN (bankAt j) s r : ℚ) := by",
        "  unfold pageOf vNatOf",
        "  have hsb : supportedB q j s = true := (supportedB_iff q j s).mpr hs",
        "  simp [hj, hsb, hr]",
        "",
        "theorem bank_wellFormed {q capN : ℕ} {sBank : NatBank} {bankAt : ℕ → PairBank}",
        "    (hcap : capN = min q 9) (hinv : checkRankInv capN sBank = true)",
        "    (hwf : ∀ j ≤ 11, checkRange 0 (numStates capN)",
        "      (checkWellFormedAt q sBank j (bankAt j)) = true)",
        "    {j : ℕ} (hj : j ≤ 11) {s : Mix.State} (hs : Supported q j s) :",
        "    ((bankAt j).get (Mix.rank capN s)).1 < R144 ∧",
        "    (∀ r < 48, readBankLane capN (bankAt j) s (r + 1) ≤",
        "      readBankLane capN (bankAt j) s r) ∧",
        "    (∀ k < 72, _root_.Alias29.Radix.unpack R144",
        "      ((bankAt j).get (Mix.rank capN s)).2 k =",
        "      readBankLane capN (bankAt j) s (if k < 4 then 0 else min 48 (k - 3))) := by",
        "  have hcnt : Mix.count s ≤ capN := hcap ▸ hs.count_le",
        "  obtain ⟨hrlt, hsinv⟩ := rank_state_inv hinv hcnt",
        "  have hsb : supportedB q j s = true := (supportedB_iff q j s).mpr hs",
        "  have h := checkRange_zero (hwf j hj) hrlt",
        "  unfold checkWellFormedAt at h",
        "  dsimp only at h",
        "  rw [hsinv, if_pos hsb] at h",
        "  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h",
        "  refine ⟨h.1.1, h.1.2, ?_⟩",
        "  intro k hk",
        "  rw [← fieldAt_eq 144]",
        "  exact h.2 k hk",
        "",
        "theorem readBankLane_le_zero (capN : ℕ) (b : PairBank) (s : Mix.State)",
        "    (hanti : ∀ r < 48, readBankLane capN b s (r + 1) ≤ readBankLane capN b s r) :",
        "    ∀ r ≤ 48, readBankLane capN b s r ≤ (b.get (Mix.rank capN s)).1 := by",
        "  have h0 : readBankLane capN b s 0 = (b.get (Mix.rank capN s)).1 := by",
        "    simp [readBankLane, pairLane]",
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
        "      have hrest : ∀ q0 ∈ rest, q0.1 < 20 := fun q0 hq => h q0 (List.mem_cons.mpr (Or.inr hq))",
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
        "def shiftsLaneSum (capN : ℕ) (b : PairBank) (ns : Mix.State) (r shift : ℕ) :",
        "    List (ℕ × ℕ) → ℕ",
        "  | [] => 0",
        "  | p :: rest =>",
        "      p.2 * readBankLane capN b ns (cl r (((p.1 : ℤ) + 1) - 5 + (shift : ℤ))) +",
        "        shiftsLaneSum capN b ns r shift rest",
        "",
        "theorem shiftsLaneSum_eq_map (capN : ℕ) (b : PairBank) (ns : Mix.State) (r shift : ℕ)",
        "    (shifts : List (ℕ × ℕ)) :",
        "    shiftsLaneSum capN b ns r shift shifts =",
        "      (shifts.map fun p =>",
        "        p.2 * readBankLane capN b ns (cl r (((p.1 : ℤ) + 1) - 5 + (shift : ℤ)))).sum := by",
        "  induction shifts with",
        "  | nil => rfl",
        "  | cons p rest ih => simp only [shiftsLaneSum, List.map_cons, List.sum_cons, ih]",
        "",
        "theorem shiftsLaneSum_zero (capN : ℕ) (b : PairBank) (ns : Mix.State) (shift : ℕ)",
        "    (shifts : List (ℕ × ℕ)) :",
        "    shiftsLaneSum capN b ns 0 shift shifts =",
        "      (shiftsAcc (b.get (Mix.rank capN ns)).1 (b.get (Mix.rank capN ns)).2",
        "        panelMask shift shifts).1 := by",
        "  have h0 : readBankLane capN b ns 0 = (b.get (Mix.rank capN ns)).1 := by",
        "    simp [readBankLane, pairLane]",
        "  induction shifts with",
        "  | nil => rfl",
        "  | cons p rest ih => simp only [shiftsLaneSum, shiftsAcc, cl_zero, h0, ih]",
        "",
        "theorem shiftsAcc_unpack (capN : ℕ) (b : PairBank) (ns : Mix.State)",
        "    (hanti : ∀ r ≤ 48, readBankLane capN b ns r ≤ (b.get (Mix.rank capN ns)).1)",
        "    (hpad : ∀ k < 72, _root_.Alias29.Radix.unpack R144 (b.get (Mix.rank capN ns)).2 k =",
        "      readBankLane capN b ns (if k < 4 then 0 else min 48 (k - 3)))",
        "    (shift : ℕ) (hshift : shift ≤ 4) (shifts : List (ℕ × ℕ))",
        "    (hidx : ∀ p ∈ shifts, p.1 < 20)",
        "    (htop : (shiftsAcc (b.get (Mix.rank capN ns)).1 (b.get (Mix.rank capN ns)).2",
        "      panelMask shift shifts).1 < R144) :",
        "    ∀ i < 48,",
        "      _root_.Alias29.Radix.unpack R144",
        "        (shiftsAcc (b.get (Mix.rank capN ns)).1 (b.get (Mix.rank capN ns)).2",
        "          panelMask shift shifts).2 i =",
        "        shiftsLaneSum capN b ns (i + 1) shift shifts ∧",
        "      shiftsLaneSum capN b ns (i + 1) shift shifts ≤",
        "        (shiftsAcc (b.get (Mix.rank capN ns)).1 (b.get (Mix.rank capN ns)).2",
        "          panelMask shift shifts).1 := by",
        "  induction shifts with",
        "  | nil =>",
        "      intro i _",
        "      rw [_root_.Alias29.Radix.field]",
        "      simp [shiftsAcc, shiftsLaneSum]",
        "  | cons p rest ih =>",
        "      simp only [shiftsAcc, shiftsLaneSum] at htop ⊢",
        "      have hp20 : p.1 < 20 := hidx p (List.mem_cons.mpr (Or.inl rfl))",
        "      have hrest : ∀ q0 ∈ rest, q0.1 < 20 := fun q0 hq => hidx q0 (List.mem_cons.mpr (Or.inr hq))",
        "      have hhead :",
        "          ∀ i < 48,",
        "            _root_.Alias29.Radix.unpack R144",
        "              (((b.get (Mix.rank capN ns)).2 >>> (144 * (p.1 + shift))) &&& panelMask) i =",
        "              readBankLane capN b ns (cl (i + 1) (((p.1 : ℤ) + 1) - 5 + (shift : ℤ))) ∧",
        "            readBankLane capN b ns (cl (i + 1) (((p.1 : ℤ) + 1) - 5 + (shift : ℤ))) ≤",
        "              (b.get (Mix.rank capN ns)).1 := by",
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
        "def edgesLaneSum (capN : ℕ) (b : PairBank) (s : Mix.State) (m older r shift : ℕ) :",
        "    List CompactEdge → ℕ",
        "  | [] => 0",
        "  | e :: rest =>",
        "      let ns := nextStateKXY s.k s.x s.y m older e",
        "      (e.flatW * readBankLane capN b ns 0 + shiftsLaneSum capN b ns r shift e.shifts) +",
        "        edgesLaneSum capN b s m older r shift rest",
        "",
        "theorem edgesLaneSum_zero (capN : ℕ) (b : PairBank) (s : Mix.State) (m older shift : ℕ)",
        "    (es : List CompactEdge) :",
        "    edgesLaneSum capN b s m older 0 shift es =",
        "      (edgesAcc capN b panelOnes panelMask s.k s.x s.y m older shift es).1 := by",
        "  induction es with",
        "  | nil => rfl",
        "  | cons e rest ih =>",
        "      have h0 : readBankLane capN b (nextStateKXY s.k s.x s.y m older e) 0 =",
        "          (b.get (Mix.rank capN (nextStateKXY s.k s.x s.y m older e))).1 := by",
        "        simp [readBankLane, pairLane]",
        "      simp only [edgesLaneSum, edgesAcc, canonNat_eq, h0, shiftsLaneSum_zero, ih]",
        "",
        "theorem edgesAcc_unpack {q capN : ℕ} {sBank : NatBank} {bankAt : ℕ → PairBank}",
        "    (hcap : capN = min q 9) (hinv : checkRankInv capN sBank = true)",
        "    (hwf : ∀ j ≤ 11, checkRange 0 (numStates capN)",
        "      (checkWellFormedAt q sBank j (bankAt j)) = true)",
        "    {j : ℕ} (hj : j < 11) (s : Mix.State) (m older shift : ℕ)",
        "    (hshift : shift ≤ 4) (es : List CompactEdge)",
        "    (hes : ∀ e ∈ es, Supported q (j + 1) (nextStateKXY s.k s.x s.y m older e) ∧",
        "      ∀ p ∈ e.shifts, p.1 < 20)",
        "    (htop : (edgesAcc capN (bankAt (j + 1)) panelOnes panelMask",
        "      s.k s.x s.y m older shift es).1 < R144) :",
        "    ∀ i < 48,",
        "      _root_.Alias29.Radix.unpack R144",
        "        (edgesAcc capN (bankAt (j + 1)) panelOnes panelMask",
        "          s.k s.x s.y m older shift es).2 i =",
        "        edgesLaneSum capN (bankAt (j + 1)) s m older (i + 1) shift es ∧",
        "      edgesLaneSum capN (bankAt (j + 1)) s m older (i + 1) shift es ≤",
        "        (edgesAcc capN (bankAt (j + 1)) panelOnes panelMask",
        "          s.k s.x s.y m older shift es).1 := by",
        "  induction es with",
        "  | nil =>",
        "      intro i _",
        "      rw [_root_.Alias29.Radix.field]",
        "      simp [edgesAcc, edgesLaneSum]",
        "  | cons e rest ih =>",
        "      simp only [edgesAcc, edgesLaneSum, canonNat_eq] at htop ⊢",
        "      have he := hes e (List.mem_cons.mpr (Or.inl rfl))",
        "      have hrest := fun e' he' => hes e' (List.mem_cons.mpr (Or.inr he'))",
        "      have wf := bank_wellFormed hcap hinv hwf (by omega : j + 1 ≤ 11) he.1",
        "      have h0 : readBankLane capN (bankAt (j + 1)) (nextStateKXY s.k s.x s.y m older e) 0 =",
        "          ((bankAt (j + 1)).get (Mix.rank capN (nextStateKXY s.k s.x s.y m older e))).1 := by",
        "        simp [readBankLane, pairLane]",
        "      rw [h0]",
        "      exact unpack_add_bounded",
        "        (unpack_add_bounded",
        "          (unpack_const_bounded _ (by omega))",
        "          (shiftsAcc_unpack capN _ _ (readBankLane_le_zero capN _ _ wf.2.1)",
        "            wf.2.2 shift hshift e.shifts he.2 (by omega))",
        "          (by omega))",
        "        (ih hrest (by omega)) htop",
        "",
        "def termsLaneSum (capN : ℕ) (eBank : EdgeBank) (b : PairBank)",
        "    (sh : ℕ) (s : Mix.State) (r : ℕ) : List RawTerm → ℕ",
        "  | [] => 0",
        "  | tm :: rest =>",
        "      tm.2.2.2.2 * edgesLaneSum capN b s tm.1 tm.2.2.1 r tm.2.2.2.1",
        "        (eBank.get (groupIdx sh tm.2.1 s.k tm.1)) +",
        "      termsLaneSum capN eBank b sh s r rest",
        "",
        "theorem termsLaneSum_zero (capN : ℕ) (eBank : EdgeBank) (b : PairBank)",
        "    (sh : ℕ) (s : Mix.State) (tms : List RawTerm) :",
        "    termsLaneSum capN eBank b sh s 0 tms =",
        "      (termsAcc capN eBank b panelOnes panelMask sh s tms).1 := by",
        "  induction tms with",
        "  | nil => rfl",
        "  | cons tm rest ih => simp only [termsLaneSum, termsAcc, canonNat_eq, edgesLaneSum_zero, ih]",
        "",
        "theorem termsAcc_unpack {q capN : ℕ} {sBank : NatBank} {eBank : EdgeBank}",
        "    {bankAt : ℕ → PairBank} (hcap : capN = min q 9) (hinv : checkRankInv capN sBank = true)",
        "    (hwf : ∀ j ≤ 11, checkRange 0 (numStates capN)",
        "      (checkWellFormedAt q sBank j (bankAt j)) = true)",
        "    {j : ℕ} (hj : j < 11) (sh : ℕ) (s : Mix.State) (tms : List RawTerm)",
        "    (htms : ∀ tm ∈ tms, tm.2.2.2.1 ≤ 4 ∧",
        "      ∀ e ∈ eBank.get (groupIdx sh tm.2.1 s.k tm.1),",
        "        Supported q (j + 1) (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e) ∧",
        "        ∀ p ∈ e.shifts, p.1 < 20)",
        "    (htop : (termsAcc capN eBank (bankAt (j + 1))",
        "      panelOnes panelMask sh s tms).1 < R144) :",
        "    ∀ i < 48,",
        "      _root_.Alias29.Radix.unpack R144",
        "        (termsAcc capN eBank (bankAt (j + 1))",
        "          panelOnes panelMask sh s tms).2 i =",
        "        termsLaneSum capN eBank (bankAt (j + 1)) sh s (i + 1) tms ∧",
        "      termsLaneSum capN eBank (bankAt (j + 1)) sh s (i + 1) tms ≤",
        "        (termsAcc capN eBank (bankAt (j + 1))",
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
        "      have hprod_lt : tm.2.2.2.2 * (edgesAcc capN (bankAt (j + 1)) panelOnes panelMask",
        "          s.k s.x s.y tm.1 tm.2.2.1 tm.2.2.2.1",
        "          (eBank.get (groupIdx sh tm.2.1 s.k tm.1))).1 < R144 :=",
        "        lt_of_le_of_lt (Nat.le_add_right _ _) htop",
        "      have hr_lt : (termsAcc capN eBank (bankAt (j + 1))",
        "          panelOnes panelMask sh s rest).1 < R144 :=",
        "        lt_of_le_of_lt (Nat.le_add_left _ _) htop",
        "      rcases Nat.eq_zero_or_pos tm.2.2.2.2 with hz | hpos",
        "      · simp only [hz, Nat.zero_mul, Nat.zero_add] at htop ⊢",
        "        exact ih hrest htop",
        "      · have hc_le : (edgesAcc capN (bankAt (j + 1)) panelOnes panelMask",
        "            s.k s.x s.y tm.1 tm.2.2.1 tm.2.2.2.1",
        "            (eBank.get (groupIdx sh tm.2.1 s.k tm.1))).1 ≤",
        "          tm.2.2.2.2 * (edgesAcc capN (bankAt (j + 1)) panelOnes panelMask",
        "            s.k s.x s.y tm.1 tm.2.2.1 tm.2.2.2.1",
        "            (eBank.get (groupIdx sh tm.2.1 s.k tm.1))).1 := by",
        "          have hm := Nat.mul_le_mul_right",
        "            (edgesAcc capN (bankAt (j + 1)) panelOnes panelMask",
        "              s.k s.x s.y tm.1 tm.2.2.1 tm.2.2.2.1",
        "              (eBank.get (groupIdx sh tm.2.1 s.k tm.1))).1",
        "            (show 1 ≤ tm.2.2.2.2 from hpos)",
        "          rwa [Nat.one_mul] at hm",
        "        have hc_lt : (edgesAcc capN (bankAt (j + 1)) panelOnes panelMask",
        "            s.k s.x s.y tm.1 tm.2.2.1 tm.2.2.2.1",
        "            (eBank.get (groupIdx sh tm.2.1 s.k tm.1))).1 < R144 :=",
        "          lt_of_le_of_lt hc_le hprod_lt",
        "        exact unpack_add_bounded",
        "          (unpack_scale_bounded tm.2.2.2.2",
        "            (edgesAcc_unpack hcap hinv hwf hj s tm.1 tm.2.2.1 tm.2.2.2.1 htm.1 _ htm.2 hc_lt) hprod_lt)",
        "          (ih hrest hr_lt) htop",
        "",
        "theorem stepSum_eq_nat (q u capN : ℕ)",
        "    (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))",
        "    (eBank : EdgeBank) (bankAt : ℕ → PairBank)",
        "    {j : ℕ} (hj : j < 11) {s : Mix.State} {r : ℕ} (hr : r ≤ 48)",
        "    (htms : ∀ tm ∈ (rawOffers q u rad quota j s).2, tm.2.2.2.1 ≤ 4 ∧",
        "      ∀ e ∈ eBank.get (groupIdx (shapeOf u j) tm.2.1 s.k tm.1),",
        "        Supported q (j + 1) (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e) ∧",
        "        ∀ p ∈ e.shifts, p.1 < 20) :",
        "    stepSum (pageOf q capN bankAt) (j + 1) r",
        "      ((offersOf q u rad quota eBank).payment j s)",
        "      ((offersOf q u rad quota eBank).items j s) =",
        "      (((rawOffers q u rad quota j s).1 +",
        "        termsLaneSum capN eBank (bankAt (j + 1))",
        "          (shapeOf u j) s r (rawOffers q u rad quota j s).2 : ℕ) : ℚ) := by",
        "  unfold stepSum offersOf",
        "  dsimp only",
        "  push_cast",
        "  congr 1",
        "  have hterms : ∀ tms : List RawTerm,",
        "      (∀ tm ∈ tms, tm.2.2.2.1 ≤ 4 ∧",
        "        ∀ e ∈ eBank.get (groupIdx (shapeOf u j) tm.2.1 s.k tm.1),",
        "          Supported q (j + 1) (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e) ∧",
        "          ∀ p ∈ e.shifts, p.1 < 20) →",
        "      ((tms.map (mkItemOf eBank (shapeOf u j) s)).map",
        "        (Item.value (pageOf q capN bankAt) (j + 1) r)).sum =",
        "        (termsLaneSum capN eBank (bankAt (j + 1)) (shapeOf u j) s r tms : ℚ) := by",
        "    intro tms hsub",
        "    induction tms with",
        "    | nil => simp [termsLaneSum]",
        "    | cons tm rest ih =>",
        "        have htm := hsub tm (List.mem_cons.mpr (Or.inl rfl))",
        "        have hrest := fun tm' h' => hsub tm' (List.mem_cons.mpr (Or.inr h'))",
        "        simp only [List.map_cons, List.sum_cons, termsLaneSum, ih hrest,",
        "          Nat.cast_add, Nat.cast_mul]",
        "        congr 1",
        "        unfold Item.value mkItemOf",
        "        dsimp only",
        "        congr 1",
        "        have hedges : ∀ es : List CompactEdge,",
        "            (∀ e ∈ es, Supported q (j + 1) (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e) ∧",
        "              ∀ p ∈ e.shifts, p.1 < 20) →",
        "            ((es.map fun e => (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e, edgeVec e)).map",
        "              fun p => laneMix (pageOf q capN bankAt) (j + 1) p.1 r tm.2.2.2.1 p.2).sum =",
        "              (edgesLaneSum capN (bankAt (j + 1)) s tm.1 tm.2.2.1 r tm.2.2.2.1 es : ℚ) := by",
        "          intro es hesub",
        "          induction es with",
        "          | nil => simp [edgesLaneSum]",
        "          | cons e erest ihe =>",
        "              have he := hesub e (List.mem_cons.mpr (Or.inl rfl))",
        "              have herest := fun e' h' => hesub e' (List.mem_cons.mpr (Or.inr h'))",
        "              simp only [List.map_cons, List.sum_cons, edgesLaneSum, ihe herest, Nat.cast_add]",
        "              congr 1",
        "              unfold laneMix",
        "              rw [pageOf_eq_lane q capN bankAt (by omega) he.1 (by omega : 0 ≤ 48)]",
        "              have hcl : ∀ ν ∈ range 20,",
        "                  edgeVec e (ν + 1) * pageOf q capN bankAt (j + 1)",
        "                    (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e)",
        "                    (cl r (((ν : ℤ) + 1) - 5 + (tm.2.2.2.1 : ℤ))) =",
        "                  ((edgeShiftSum e.shifts ν *",
        "                    readBankLane capN (bankAt (j + 1))",
        "                      (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e)",
        "                      (cl r (((ν : ℤ) + 1) - 5 + (tm.2.2.2.1 : ℤ))) : ℕ) : ℚ) := by",
        "                intro ν _",
        "                rw [pageOf_eq_lane q capN bankAt (by omega) he.1 (cl_le _ _)]",
        "                simp [edgeVec]",
        "              rw [sum_congr rfl hcl, ← Nat.cast_sum, sum_edgeShiftSum e.shifts he.2,",
        "                ← shiftsLaneSum_eq_map]",
        "              simp [edgeVec]",
        "        exact hedges _ htm.2",
        "  exact hterms _ htms",
        "",
        "theorem step_checked {q u capN : ℕ}",
        "    {rad : ℕ → ℕ → ℕ → ℕ} {quota : ℕ → List (ℕ × ℕ × ℕ)}",
        "    {sBank : NatBank} {eBank : EdgeBank} {bankAt : ℕ → PairBank}",
        "    (hcap : capN = min q 9) (hinv : checkRankInv capN sBank = true)",
        "    (hstep : ∀ j < 11, checkRange 0 (numStates capN)",
        "      (checkStepAt q u capN rad quota sBank eBank panelOnes panelMask",
        "        j (bankAt j) (bankAt (j + 1))) = true)",
        "    {j : ℕ} (hj : j < 11) {s : Mix.State} (hs : Supported q j s) :",
        "    (∀ tm ∈ (rawOffers q u rad quota j s).2, tm.2.2.2.1 ≤ 4 ∧",
        "      ∀ e ∈ eBank.get (groupIdx (shapeOf u j) tm.2.1 s.k tm.1),",
        "        Supported q (j + 1) (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e) ∧",
        "        ∀ p ∈ e.shifts, p.1 < 20) ∧",
        "    (let ap := stepAcc q u capN rad quota eBank panelOnes panelMask j (bankAt (j + 1)) s",
        "     ap.1 < R144 ∧ ap.1 ≤ 2 ^ 68 * readBankLane capN (bankAt j) s 0 ∧",
        "     ∀ i < 48, _root_.Alias29.Radix.unpack R144 ap.2 i ≤",
        "       2 ^ 68 * readBankLane capN (bankAt j) s (i + 1)) := by",
        "  have hcnt : Mix.count s ≤ capN := hcap ▸ hs.count_le",
        "  obtain ⟨hrlt, hsinv⟩ := rank_state_inv hinv hcnt",
        "  have hsb : supportedB q j s = true := (supportedB_iff q j s).mpr hs",
        "  have h := checkRange_zero (hstep j hj) hrlt",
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
        "    exact ⟨(supportedB_iff _ _ _).mp hee.1, hee.2⟩",
        "  · intro i hi",
        "    rw [← fieldAt_eq 144]",
        "    exact h.2 i hi",
        "",
        "/-- Polymorphic `Receipt` constructor from split per-cell kernel checks. -/",
        "theorem receiptOfCellChecks {q u capN : ℕ}",
        "    {rad : ℕ → ℕ → ℕ → ℕ} {quota : ℕ → List (ℕ × ℕ × ℕ)}",
        "    {sBank gBank : NatBank} {eBank : EdgeBank} {bankAt : ℕ → PairBank}",
        "    (hcap : capN = min q 9) (hinv : checkRankInv capN sBank = true)",
        "    (hwf : ∀ j ≤ 11, checkRange 0 (numStates capN)",
        "      (checkWellFormedAt q sBank j (bankAt j)) = true)",
        "    (hstep : ∀ j < 11, checkRange 0 (numStates capN)",
        "      (checkStepAt q u capN rad quota sBank eBank panelOnes panelMask",
        "        j (bankAt j) (bankAt (j + 1))) = true)",
        "    (hguard : checkRange 0 (numStates capN)",
        "      (checkGuardAt q sBank gBank (bankAt 11)) = true) :",
        "    Receipt q (pageOf q capN bankAt) (offersOf q u rad quota eBank) (guardOf q gBank) where",
        "  nz := by",
        "    intro j _ s _ r _",
        "    unfold pageOf",
        "    exact Nat.cast_nonneg _",
        "  anti := by",
        "    intro j hj s hs r hr",
        "    rw [pageOf_eq_lane q capN bankAt hj hs (by omega),",
        "      pageOf_eq_lane q capN bankAt hj hs (by omega)]",
        "    exact Nat.cast_le.mpr ((bank_wellFormed hcap hinv hwf hj hs).2.1 r hr)",
        "  wt := by",
        "    intro j hj s hs it hit",
        "    have hchk := (step_checked hcap hinv hstep hj hs).1",
        "    unfold offersOf at hit",
        "    dsimp only at hit",
        "    rw [List.mem_map] at hit",
        "    rcases hit with ⟨tm, htm, rfl⟩",
        "    refine ⟨Nat.cast_nonneg _, ?_⟩",
        "    intro p hp",
        "    unfold mkItemOf at hp",
        "    dsimp only at hp",
        "    rw [List.mem_map] at hp",
        "    rcases hp with ⟨e, he, rfl⟩",
        "    exact ⟨((hchk tm htm).2 e he).1, edgeVec_nonneg e⟩",
        "  step := by",
        "    intro j hj s hs r hr",
        "    obtain ⟨htms, hlt, h0, hpos⟩ := step_checked hcap hinv hstep hj hs",
        "    unfold StepHolds",
        "    rw [stepSum_eq_nat q u capN rad quota eBank bankAt hj hr htms,",
        "      pageOf_eq_lane q capN bankAt (by omega) hs hr]",
        "    have hcast : (2 : ℚ) ^ 68 * (readBankLane capN (bankAt j) s r : ℚ) =",
        "        ((2 ^ 68 * readBankLane capN (bankAt j) s r : ℕ) : ℚ) := by push_cast; ring",
        "    rw [hcast]",
        "    apply Nat.cast_le.mpr",
        "    cases r with",
        "    | zero =>",
        "        rw [termsLaneSum_zero]",
        "        exact h0",
        "    | succ i =>",
        "        have hi : i < 48 := by omega",
        "        have hlt' : (rawOffers q u rad quota j s).1 +",
        "            (termsAcc capN eBank (bankAt (j + 1))",
        "              panelOnes panelMask (shapeOf u j) s (rawOffers q u rad quota j s).2).1 < R144 := hlt",
        "        have hunp :=",
        "          unpack_add_bounded",
        "            (unpack_const_bounded (rawOffers q u rad quota j s).1 (by omega))",
        "            (termsAcc_unpack hcap hinv hwf hj (shapeOf u j) s",
        "              (rawOffers q u rad quota j s).2 htms (by omega))",
        "            hlt' i hi",
        "        have h1 : _root_.Alias29.Radix.unpack R144",
        "            (stepAcc q u capN rad quota eBank panelOnes panelMask j",
        "              (bankAt (j + 1)) s).2 i =",
        "            (rawOffers q u rad quota j s).1 +",
        "              termsLaneSum capN eBank (bankAt (j + 1))",
        "                (shapeOf u j) s (i + 1) (rawOffers q u rad quota j s).2 := hunp.1",
        "        rw [← h1]",
        "        exact hpos i hi",
        "  last := by",
        "    intro s hs r hr",
        "    have hcnt : Mix.count s ≤ capN := hcap ▸ hs.count_le",
        "    obtain ⟨hrlt, hsinv⟩ := rank_state_inv hinv hcnt",
        "    have hsb : supportedB q 11 s = true := (supportedB_iff q 11 s).mpr hs",
        "    have h := checkRange_zero hguard hrlt",
        "    unfold checkGuardAt at h",
        "    dsimp only at h",
        "    rw [hsinv, if_pos hsb] at h",
        "    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h",
        "    have hr49 : r < 49 := by omega",
        "    have hle := h r hr49",
        "    unfold guardOf",
        "    rw [pageOf_eq_lane q capN bankAt (by decide) hs hr]",
        "    have hden : (0 : ℚ) < (guardDen q s : ℚ) := by",
        "      unfold guardDen",
        "      exact Nat.cast_pos.mpr (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))",
        "    rw [div_le_iff₀ hden, ← Nat.cast_mul]",
        "    exact Nat.cast_le.mpr hle",
        "",
        "/-! ### Polymorphic Root-Fiber Carriers, `ScalarRootBound`, and `CellTableC` Builders -/",
        "",
        "set_option linter.constructorNameAsVariable false",
        "",
        "/-- Concrete root-fiber sample space for Product cell `(k, q)`. -/",
        "abbrev CCell (k : Fin 3) (q : ℕ) : Type := Option (Fin (Event.width k) × Batch.Bucket q)",
        "",
        "def ticket0Cell : _root_.Alias29.Digest.Ticket :=",
        "  ((⟨0, by decide⟩, ⟨0, by decide⟩), ⟨0, by decide⟩)",
        "",
        "def ticket1Cell : _root_.Alias29.Digest.Ticket :=",
        "  ((⟨1, by decide⟩, ⟨0, by decide⟩), ⟨0, by decide⟩)",
        "",
        "def site0Cell (k : Fin 3) : Fin (Event.width k) :=",
        "  ⟨0, (Event.limits k).1⟩",
        "",
        "def witnessBucketCell {q : ℕ} (j : Fin q) (h : Fin q) : _root_.Alias29.Digest.Ticket :=",
        "  if h.val ≤ j.val then ticket0Cell else ticket1Cell",
        "",
        "def rootHitsCell (k : Fin 3) {q : ℕ} (s₀ : Fin (Event.width k)) (a : Batch.Bucket q) : ℕ :=",
        "  (univ.filter (fun h : Fin q => Event.owner k (a h) = s₀)).card",
        "",
        "theorem card_le_fin {q : ℕ} (j : Fin q) :",
        "    (@Finset.filter (Fin q) (fun h => h.val ≤ j.val)",
        "      (fun h => Nat.decLe h.val j.val) Finset.univ).card = j.val + 1 := by",
        "  let S := @Finset.filter (Fin q) (fun h => h.val ≤ j.val)",
        "    (fun h => Nat.decLe h.val j.val) Finset.univ",
        "  have himg : S.image Fin.val = Finset.range (j.val + 1) := by",
        "    ext m",
        "    simp only [S, mem_image, mem_filter, mem_univ, true_and, mem_range]",
        "    constructor",
        "    · rintro ⟨h, hle, rfl⟩; omega",
        "    · intro hm",
        "      exact ⟨⟨m, lt_of_le_of_lt (Nat.le_of_lt_succ hm) j.isLt⟩, Nat.le_of_lt_succ hm, rfl⟩",
        "  rw [← Finset.card_image_of_injective S (fun _ _ h => Fin.ext h), himg, Finset.card_range]",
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
        "def fiberSetCell (k : Fin 3) {q : ℕ} (j : Fin q) :",
        "    Finset (Fin (Event.width k) × Batch.Bucket q) :=",
        "  univ.filter (fun p => rootHitsCell k p.1 p.2 = j.val + 1)",
        "",
        "theorem mem_fiberSetCell (k : Fin 3) {q : ℕ} (j : Fin q)",
        "    (p : Fin (Event.width k) × Batch.Bucket q) :",
        "    p ∈ fiberSetCell k j ↔ rootHitsCell k p.1 p.2 = j.val + 1 :=",
        "  mem_filter_univ p",
        "",
        "theorem sum_fiberSetCell_const (k : Fin 3) {q : ℕ} (j : Fin q) (c : ℚ) :",
        "    (∑ p : Fin (Event.width k) × Batch.Bucket q,",
        "      if rootHitsCell k p.1 p.2 = j.val + 1 then c else 0) =",
        "      ((fiberSetCell k j).card : ℚ) * c := by",
        "  have h1 : (∑ p : Fin (Event.width k) × Batch.Bucket q,",
        "      if rootHitsCell k p.1 p.2 = j.val + 1 then c else 0) =",
        "      ∑ p ∈ fiberSetCell k j, c := by",
        "    unfold fiberSetCell",
        "    exact (Finset.sum_filter (s := Finset.univ)",
        "      (p := fun p : Fin (Event.width k) × Batch.Bucket q => rootHitsCell k p.1 p.2 = j.val + 1)",
        "      (f := fun _ => c)).symm",
        "  exact h1.trans ((Finset.sum_const c).trans (nsmul_eq_mul _ _))",
        "",
        "attribute [local irreducible] fiberSetCell",
        "",
        "theorem rootHitsCell_witness (k : Fin 3) {q : ℕ} (j : Fin q) :",
        "    rootHitsCell k (site0Cell k) (witnessBucketCell j) = j.val + 1 := by",
        "  have hw16 : 1 < Event.width k := by",
        "    fin_cases k <;> unfold Event.width <;> decide",
        "  have h0 : Event.owner k ticket0Cell = site0Cell k := by",
        "    apply Fin.ext",
        "    change 0 % Event.width k = 0",
        "    exact Nat.zero_mod _",
        "  have h1 : Event.owner k ticket1Cell ≠ site0Cell k := by",
        "    intro e",
        "    have hv := congrArg Fin.val e",
        "    change 1 % Event.width k = 0 at hv",
        "    rw [Nat.mod_eq_of_lt hw16] at hv",
        "    omega",
        "  have hiff : ∀ h : Fin q,",
        "      Event.owner k (witnessBucketCell j h) = site0Cell k ↔ h.val ≤ j.val := by",
        "    intro h",
        "    unfold witnessBucketCell",
        "    by_cases hh : h.val ≤ j.val",
        "    · rw [if_pos hh]",
        "      exact ⟨fun _ => hh, fun _ => h0⟩",
        "    · rw [if_neg hh]",
        "      exact ⟨fun he => (h1 he).elim, fun hle => (hh hle).elim⟩",
        "  have hfilt :",
        "      univ.filter (fun h : Fin q => Event.owner k (witnessBucketCell j h) = site0Cell k) =",
        "      @Finset.filter (Fin q) (fun h => h.val ≤ j.val)",
        "        (fun h => Nat.decLe h.val j.val) Finset.univ := by",
        "    ext h",
        "    simp only [mem_filter, mem_univ, true_and]",
        "    exact hiff h",
        "  unfold rootHitsCell",
        "  rw [hfilt]",
        "  exact card_le_fin j",
        "",
        "theorem fiberSetCell_nonempty (k : Fin 3) {q : ℕ} (j : Fin q) :",
        "    (fiberSetCell k j).Nonempty :=",
        "  ⟨(site0Cell k, witnessBucketCell j), (mem_fiberSetCell k j _).2 (rootHitsCell_witness k j)⟩",
        "",
        "noncomputable def nuWtCell (k : Fin 3) {q : ℕ} (j : Fin q) : CCell k q → ℚ",
        "  | none => ((q : ℚ) - ((j.val + 1 : ℕ) : ℚ)) / (q : ℚ)",
        "  | some p =>",
        "      if rootHitsCell k p.1 p.2 = j.val + 1 then",
        "        (((j.val + 1 : ℕ) : ℚ) / (q : ℚ)) / ((fiberSetCell k j).card : ℚ)",
        "      else 0",
        "",
        "theorem nuWtCell_nonneg (k : Fin 3) {q : ℕ} (j : Fin q) (c : CCell k q) :",
        "    0 ≤ nuWtCell k j c := by",
        "  cases c with",
        "  | none =>",
        "      change 0 ≤ ((q : ℚ) - ((j.val + 1 : ℕ) : ℚ)) / (q : ℚ)",
        "      have hj : ((j.val + 1 : ℕ) : ℚ) ≤ (q : ℚ) := by",
        "        exact_mod_cast Nat.succ_le_of_lt j.isLt",
        "      have hq0 : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q",
        "      exact div_nonneg (by linarith) hq0",
        "  | some p =>",
        "      change 0 ≤ if rootHitsCell k p.1 p.2 = j.val + 1 then",
        "        (((j.val + 1 : ℕ) : ℚ) / (q : ℚ)) / ((fiberSetCell k j).card : ℚ) else 0",
        "      split_ifs <;> positivity",
        "",
        "theorem nuWtCell_unit (k : Fin 3) {q : ℕ} (j : Fin q) :",
        "    ∑ c : CCell k q, nuWtCell k j c = 1 := by",
        "  let w : ℚ := (((j.val + 1 : ℕ) : ℚ) / (q : ℚ)) / ((fiberSetCell k j).card : ℚ)",
        "  have hopt : (∑ c : CCell k q, nuWtCell k j c) =",
        "      ((q : ℚ) - ((j.val + 1 : ℕ) : ℚ)) / (q : ℚ) + ((fiberSetCell k j).card : ℚ) * w :=",
        "    (Fintype.sum_option (nuWtCell k j)).trans",
        "      (congrArg ((nuWtCell k j none) + ·) (sum_fiberSetCell_const k j w))",
        "  have hpos : (0 : ℚ) < ((fiberSetCell k j).card : ℚ) :=",
        "    Nat.cast_pos.mpr (card_pos.mpr (fiberSetCell_nonempty k j))",
        "  have hne : ((fiberSetCell k j).card : ℚ) ≠ 0 := hpos.ne'",
        "  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)",
        "  have hq_ne : (q : ℚ) ≠ 0 := hq_pos.ne'",
        "  rw [hopt]",
        "  dsimp only [w]",
        "  field_simp [hne, hq_ne]",
        "  ring",
        "",
        "/-- Concrete conditional root-share law `ν_j` on `CCell k q` for Product cell `(k, q)`. -/",
        "def νCell (k : Fin 3) {q : ℕ} (j : Fin q) : Short2755.Primary.RateAudit.Law (CCell k q) where",
        "  wt := nuWtCell k j",
        "  pos := nuWtCell_nonneg k j",
        "  unit := nuWtCell_unit k j",
        "",
        "def siteOrdMassCell (k : Fin 3) {q : ℕ} (s₀ : Fin (Event.width k)) (a : Batch.Bucket q) : ℚ :=",
        "  (Load.unitCap k / (Fintype.card (Reentry.Core k) : ℚ)) *",
        "    ∑ z ∈ univ.filter (fun z : Reentry.Core k => z.1 = s₀), Reentry.atCore k a z",
        "",
        "/-- Concrete scaled site ordinary score `Z_j` on `CCell k q` for Product cell `(k, q)`. -/",
        "def ZCell (k : Fin 3) {q : ℕ} (j : Fin q) : CCell k q → ℚ",
        "  | none => 0",
        "  | some p => ((q : ℚ) / ((j.val + 1 : ℕ) : ℚ)) * siteOrdMassCell k p.1 p.2",
        "",
        "theorem atCore_nonneg (k : Fin 3) {q : ℕ} (a : Batch.Bucket q) (z : Reentry.Core k) :",
        "    0 ≤ Reentry.atCore k a z := by",
        "  unfold Reentry.atCore Reentry.observed",
        "  exact mul_nonneg (Lanes.massPos _) ((Reentry.guardData _).obs _ _)",
        "",
        "theorem hZCell (k : Fin 3) {q : ℕ} : ∀ j : Fin q, ∀ c : CCell k q, 0 ≤ ZCell k j c := by",
        "  intro j c",
        "  cases c with",
        "  | none => exact le_rfl",
        "  | some p =>",
        "      unfold ZCell siteOrdMassCell",
        "      refine mul_nonneg (by positivity) (mul_nonneg ?_ ?_)",
        "      · exact div_nonneg (Load.capPos k) (Nat.cast_nonneg _)",
        "      · exact sum_nonneg fun z _ => atCore_nonneg k p.2 z",
        "",
        "def aOf (k : Fin 3) : ℚ := if k.val = 0 then 1 else 15 / 82",
        "def bOf (k : Fin 3) : ℚ := if k.val = 0 then 0 else 67 / 82",
        "def t16Of (k : Fin 3) : ℚ := if k.val = 0 then Moment.width else (82 / 149) * Moment.width",
        "",
        "theorem haOf (k : Fin 3) : 0 ≤ aOf k := by unfold aOf; split_ifs <;> norm_num",
        "theorem hbOf (k : Fin 3) : 0 ≤ bOf k := by unfold bOf; split_ifs <;> norm_num",
        "theorem habOf (k : Fin 3) : aOf k + bOf k = 1 := by unfold aOf bOf; split_ifs <;> norm_num",
        "theorem ht16Of (k : Fin 3) : 0 < t16Of k := by unfold t16Of Moment.width; split_ifs <;> norm_num",
        "",
        "theorem hwidOf (k : Fin 3) : (aOf k + 2 * bOf k) * t16Of k = Moment.width := by",
        "  unfold aOf bOf t16Of",
        "  by_cases h0 : k.val = 0",
        "  · simp [h0]",
        "  · simp [h0]; ring",
        "",
        "def wRoot (u q : ℕ) (j : Fin q) : ℚ :=",
        "  (u : ℚ) * ((Nat.choose q (j.val + 1) : ℚ) *",
        "    ((u - 1 : ℕ) : ℚ) ^ (q - (j.val + 1)) / (u : ℚ) ^ q)",
        "",
        "theorem hw0Root (u q : ℕ) (j : Fin q) : 0 ≤ wRoot u q j := by unfold wRoot; positivity",
        "",
        "def rsRoot {q : ℕ} (j : Fin q) : Mix.State := ⟨j.val + 1, 0, 0, 0, 0⟩",
        "",
        "def scRoot (u q : ℕ) (j : Fin q) : ℚ :=",
        "  1 / ((u : ℚ) * rho ^ (q - (j.val + 1)) * (2 : ℚ) ^ 172)",
        "",
        "theorem hscRoot (u q : ℕ) (j : Fin q) : 0 ≤ scRoot u q j := by unfold scRoot rho; positivity",
        "",
        "theorem hroot_of_lt8 {q : ℕ} (j : Fin q) (h8 : j.val < 8) : Supported q 0 (rsRoot j) := by",
        "  have hjq : j.val + 1 ≤ q := Nat.succ_le_of_lt j.isLt",
        "  have hj8 : j.val + 1 ≤ 8 := by omega",
        "  refine ⟨by omega, le_min hjq hj8, ?_, ?_⟩",
        "  · simp only [Mix.count, rsRoot, Nat.add_zero]",
        "    exact le_min hjq (by omega)",
        "  · rw [if_pos rfl]",
        "    exact ⟨show 1 ≤ j.val + 1 by omega, rfl, rfl, rfl, rfl⟩",
        "",
        "def LRootLe8 (u q : ℕ) (V : ChainDetailed.Page) (j : Fin q) (r : ℕ) : ℚ :=",
        "  scRoot u q j * V 0 (rsRoot j) r",
        "",
        "def LRootGe9 (u q : ℕ) (V : ChainDetailed.Page) (scalar0 : ℕ → ℕ) (j : Fin q) (r : ℕ) : ℚ :=",
        "  if j.val < 8 then scRoot u q j * V 0 (rsRoot j) r",
        "  else (scalar0 (j.val + 1) : ℚ) / ((u : ℚ) * (2 : ℚ) ^ 244)",
        "",
        "/-- Named status-(c) OPEN scalar root-mean bound for `q ≥ 9` cells on roots `k' = j.val + 1 ≥ 9`:",
        "for `¬ (j.val < 8)`, the conditional expected score `(ν j).ev (Z j)` is bounded by",
        "`Load.unitCap k * L j 0` (`scalar0 (j.val + 1) / (u * 2^244)`). -/",
        "def ScalarRootBound {q : ℕ} {C : Type} [Fintype C] (k : Fin 3)",
        "    (ν : Fin q → Short2755.Primary.RateAudit.Law C)",
        "    (Z : Fin q → C → ℚ) (L : Fin q → ℕ → ℚ) : Prop :=",
        "  ∀ j : Fin q, ¬ (j.val < 8) → (ν j).ev (Z j) ≤ Load.unitCap k * L j 0",
        "",
        "theorem scalarLane_of_bound {q : ℕ} {C : Type} [Fintype C] (k : Fin 3)",
        "    (ν : Fin q → Short2755.Primary.RateAudit.Law C)",
        "    (Z : Fin q → C → ℚ) (hZ : ∀ j c, 0 ≤ Z j c)",
        "    (L : Fin q → ℕ → ℚ) (t16 : ℚ) (ht : 0 < t16)",
        "    (hLconst : ∀ j : Fin q, ¬ (j.val < 8) → ∀ r, L j r = L j 0)",
        "    (hscalar : ScalarRootBound k ν Z L) :",
        "    ∀ j : Fin q, ¬ (j.val < 8) → ∀ r, r ≤ 48 →",
        "      Reentry.fee1 (ν j) (Z j) (Reentry.Th t16 r) ≤ Load.unitCap k * L j r := by",
        "  intro j hj r _",
        "  have hTh : 0 ≤ Reentry.Th t16 r := by",
        "    unfold Reentry.Th",
        "    split_ifs",
        "    · exact le_rfl",
        "    · positivity",
        "  have hle : Reentry.fee1 (ν j) (Z j) (Reentry.Th t16 r) ≤ (ν j).ev (Z j) := by",
        "    unfold Reentry.fee1 Short2755.Primary.RateAudit.Law.ev",
        "    exact Finset.sum_le_sum fun c _ =>",
        "      mul_le_mul_of_nonneg_left (Draw2754P.DiagLemmas.fee_le_self hTh (hZ j c)) ((ν j).pos c)",
        "  rw [hLconst j hj r]",
        "  exact hle.trans (hscalar j hj)",
        "",
        "def cellTableLe8OfReceipt (k : Fin 3) (i : Fin 28) {q : ℕ} (hq8 : q ≤ 8)",
        "    {V : ChainDetailed.Page} {O : Offers} {G : Mix.State → ℕ → ℚ}",
        "    (R : Receipt q V O G) {C : Type} [Fintype C]",
        "    (ν : Fin q → Short2755.Primary.RateAudit.Law C)",
        "    (Z : Fin q → C → ℚ) (hZ : ∀ j c, 0 ≤ Z j c)",
        "    (Cst : Reentry.PPage) : Reentry.CellTableC k i where",
        "  ι := Fin q",
        "  C := C",
        "  finι := inferInstance",
        "  finC := inferInstance",
        "  w := wRoot (Event.width k) q",
        "  ν := ν",
        "  Z := Z",
        "  L := LRootLe8 (Event.width k) q V",
        "  a := aOf k",
        "  b := bOf k",
        "  t16 := t16Of k",
        "  hw0 := hw0Root (Event.width k) q",
        "  hZ := hZ",
        "  ha := haOf k",
        "  hb := hbOf k",
        "  hab := habOf k",
        "  ht := ht16Of k",
        "  hwid := hwidOf k",
        "  q := q",
        "  V := V",
        "  Cst := Cst",
        "  O := O",
        "  G := G",
        "  R := R",
        "  st := fun _ => True",
        "  rs := rsRoot",
        "  sc := scRoot (Event.width k) q",
        "  hroot := fun j _ => hroot_of_lt8 j (lt_of_lt_of_le j.isLt hq8)",
        "  hsc := fun j _ => hscRoot (Event.width k) q j",
        "  hL := fun _ _ _ => rfl",
        "  scalarLane := fun _ h => (h trivial).elim",
        "",
        "def cellTableLe8FromReceipt (k : Fin 3) (i : Fin 28) {q : ℕ} (hq8 : q ≤ 8)",
        "    {V : ChainDetailed.Page} {O : Offers} {G : Mix.State → ℕ → ℚ}",
        "    (R : Receipt q V O G) (Cst : Reentry.PPage) : Reentry.CellTableC k i :=",
        "  cellTableLe8OfReceipt k i hq8 R (νCell k) (ZCell k) (hZCell k) Cst",
        "",
        "def cellTableGe9OfReceipt (k : Fin 3) (i : Fin 28) {q : ℕ} (scalar0 : ℕ → ℕ)",
        "    {V : ChainDetailed.Page} {O : Offers} {G : Mix.State → ℕ → ℚ}",
        "    (R : Receipt q V O G) {C : Type} [Fintype C]",
        "    (ν : Fin q → Short2755.Primary.RateAudit.Law C)",
        "    (Z : Fin q → C → ℚ) (hZ : ∀ j c, 0 ≤ Z j c)",
        "    (Cst : Reentry.PPage)",
        "    (hscalar : ScalarRootBound k ν Z (LRootGe9 (Event.width k) q V scalar0)) :",
        "    Reentry.CellTableC k i where",
        "  ι := Fin q",
        "  C := C",
        "  finι := inferInstance",
        "  finC := inferInstance",
        "  w := wRoot (Event.width k) q",
        "  ν := ν",
        "  Z := Z",
        "  L := LRootGe9 (Event.width k) q V scalar0",
        "  a := aOf k",
        "  b := bOf k",
        "  t16 := t16Of k",
        "  hw0 := hw0Root (Event.width k) q",
        "  hZ := hZ",
        "  ha := haOf k",
        "  hb := hbOf k",
        "  hab := habOf k",
        "  ht := ht16Of k",
        "  hwid := hwidOf k",
        "  q := q",
        "  V := V",
        "  Cst := Cst",
        "  O := O",
        "  G := G",
        "  R := R",
        "  st := fun j : Fin q => j.val < 8",
        "  rs := rsRoot",
        "  sc := scRoot (Event.width k) q",
        "  hroot := fun j hj => hroot_of_lt8 j hj",
        "  hsc := fun j _ => hscRoot (Event.width k) q j",
        "  hL := fun j hj _ => if_pos hj",
        "  scalarLane := scalarLane_of_bound k ν Z hZ",
        "    (LRootGe9 (Event.width k) q V scalar0) (t16Of k) (ht16Of k)",
        "    (fun j hj r => by unfold LRootGe9; rw [if_neg hj, if_neg hj])",
        "    hscalar",
        "",
        "def cellTableGe9FromReceipt (k : Fin 3) (i : Fin 28) {q : ℕ} (scalar0 : ℕ → ℕ)",
        "    {V : ChainDetailed.Page} {O : Offers} {G : Mix.State → ℕ → ℚ}",
        "    (R : Receipt q V O G) (Cst : Reentry.PPage)",
        "    (hscalar : ScalarRootBound k (νCell k) (ZCell k)",
        "      (LRootGe9 (Event.width k) q V scalar0)) :",
        "    Reentry.CellTableC k i :=",
        "  cellTableGe9OfReceipt k i scalar0 R (νCell k) (ZCell k) (hZCell k) Cst hscalar",
        "",
        "#print axioms checkRankInv9_ok",
        "#print axioms checkStepFast_to_checkStep",
        "#print axioms receiptOfCellChecks",
        "#print axioms νCell",
        "#print axioms hZCell",
        "#print axioms scalarLane_of_bound",
        "#print axioms cellTableLe8FromReceipt",
        "#print axioms cellTableGe9FromReceipt",
        "end",
        "end Uniform2754.ChainDetailed.Product.CellCommon",
        "",
    ]
    return {"src/Uniform2752FinalPProductCellCommon.lean": "\n".join(lines).encode("utf-8")}


def emit_shared_ebank_modules(edge_groups=None):
    """Emit shared 40-cell EBankDefs + EBank01..16 + EBank (18 modules total)."""
    if edge_groups is None:
        _, edge_groups = build_shared_shape_tables()

    # The final rank slice supplies each executable edge proposal.
    # Three shape-4 scans and the final shape-5 scan have split data modules.
    splits = {(4, 2): 2, (4, 3): 2, (4, 4): 2, (5, 4): 1}
    scans = [(sh, m) for sh in ALL_SHAPES for m in range(1 if sh == 0 else 5)]
    defs_lines = ["import Uniform2752ProductEdges"]
    for sh, m in scans:
        suffix = splits.get((sh, m), "")
        defs_lines.append(f"import Uniform2752FinalPProductRankCertK_{sh}_{m}_D{suffix}")
    defs_lines += """import Mathlib.Tactic.Eval

/-! Reuse the executable rank scans for the proposed edges. The materialized
rows are checked separately by the rank slice proofs. -/
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.SharedEBank

open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.RankCert
open Uniform2752ProductEdges
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private def source : Nat → Nat → List StoreK""".splitlines()
    for sh, m in scans:
        suffix = f"_{splits[sh, m]}" if (sh, m) in splits else ""
        defs_lines.append(f"  | {sh}, {m} => PSK_{sh}_{m}{suffix}")
    defs_lines += """  | _, _ => []

private def finish (m : Nat) : Nat → List PolyAB → List PolyAB
  | _, [] => []
  | k, v :: r =>
      (if k == 0 then [] else filterActiveAB (k+m) 1 v) :: finish m (k+1) r

private def proposal (idx : Nat) : List CompactEdge :=
  let m := idx%5
  let k := idx/5%9
  let role := idx/45%3
  let sh := shapeFromCompactIdx5 (idx/135)
  if idx ≥ 675 ∨ k+m > 8 ∨ (sh = 0 ∧ m ≠ 0) ∨ (role ≠ 0 ∧ (sh < 4 ∨ m = 0)) then []
  else
    let data := ((source sh m).getLast?.getD default).1
    let rows := fromBasis role k m (data.1, data.2.map (finish m 0))
    (rows.getD []).map (makeEdge sh k m)""".splitlines()
    for b in range(128):
        defs_lines += [
            "",
            "set_option maxHeartbeats 0 in",
            "set_option maxRecDepth 1000000 in",
            f"def rawSub_{b} : EdgeBank := eval% EdgeBank.build proposal 3 {b} 128",
        ]
    tree = _emit_bank_tree(lambda b, _s: f"rawSub_{b}", 7)
    defs_lines += [
        "",
        f"def proposed : EdgeBank := {tree}",
        "",
        "def sharedRankGroupLeaf := limit proposed",
        "def buildSharedRankGroupBank : EdgeBank := checked proposed",
        "def sharedEBank : EdgeBank := checked proposed",
        "",
        "/- Compatibility with the old subbank equalities. -/",
    ]
    defs_lines += [f"def eSub_{b} : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 {b} 128"
                   for b in range(128)]
    defs_lines += ["", "end Uniform2754.ChainDetailed.Product.SharedEBank", ""]

    modules = {
        "src/Uniform2752FinalPProductEBankDefs.lean": "\n".join(defs_lines).encode("utf-8"),
    }

    for idx in range(16):
        lo = 8 * idx
        hi = lo + 8
        tag = f"{idx + 1:02d}"
        sl_lines = [
            "import Uniform2752FinalPProductEBankDefs",
            "",
            "/-!",
            "Statement and proofs; built by the lead before landing.",
            "",
            "Generated by `python3 -B -m generators.CandidateProductCells`.",
            "",
            f"Statement first. Kernel-checked `sharedEBank` slice equalities `eSub_eq_{lo}`..`eSub_eq_{hi - 1}`",
            f"(slice `{tag}` of `16`, 8 sub-banks per module, targeting ~7 GB RAM).",
            "Namespace `Uniform2754.ChainDetailed.Product.SharedEBank`.",
            "Status of pieces: pure `EdgeBank` equalities closed by `decide +kernel` (status (a)).",
            "-/",
            "set_option autoImplicit false",
            "",
            "namespace Uniform2754.ChainDetailed.Product.SharedEBank",
            "",
            "set_option Elab.async false",
            "open Uniform2754.ChainDetailed.Product.CellCommon",
            "set_option maxHeartbeats 20000000",
            "set_option maxRecDepth 64000",
            "set_option exponentiation.threshold 100000",
            "",
        ]
        for b in range(lo, hi):
            sl_lines.append(
                f"theorem eSub_eq_{b} : eSub_{b} = EdgeBank.build sharedRankGroupLeaf 3 {b} 128 := by decide +kernel"
            )
        sl_lines.append("")
        for b in range(lo, hi):
            sl_lines.append(f"#print axioms eSub_eq_{b}")
        sl_lines += [
            "end Uniform2754.ChainDetailed.Product.SharedEBank",
            "",
        ]
        modules[f"src/Uniform2752FinalPProductEBank{tag}.lean"] = "\n".join(sl_lines).encode("utf-8")

    unfold_rhs = _emit_bank_tree(lambda b, s: f"(EdgeBank.build f 3 {b} {s})", 7)
    congr_term = _emit_congr_tree(lambda b, _s: f"eSub_eq_{b}", "edgeBank_bit_eq", 7)
    asm_lines = [
        "import Uniform2752FinalPProductEBankDefs",
        *[f"import Uniform2752FinalPProductEBank{idx + 1:02d}" for idx in range(16)],
        "",
        "/-!",
        "Statement and proofs; built by the lead before landing.",
        "",
        "Generated by `python3 -B -m generators.CandidateProductCells`.",
        "",
        "Statement first. Zero-`rw` congruence assembly of `sharedEBank_eq : sharedEBank = buildSharedRankGroupBank`",
        "from `Uniform2752FinalPProductEBank01..16`.",
        "Namespace `Uniform2754.ChainDetailed.Product.SharedEBank`.",
        "Status of pieces: proved equality (status (a), no open inputs).",
        "-/",
        "set_option autoImplicit false",
        "",
        "namespace Uniform2754.ChainDetailed.Product.SharedEBank",
        "",
        "set_option Elab.async false",
        "open Uniform2754.ChainDetailed.Product.CellCommon",
        "",
        "private theorem edgeBank_unfold7 (f : ℕ → List CompactEdge) :",
        f"    EdgeBank.build f 10 0 1 = {unfold_rhs} := rfl",
        "",
        "theorem sharedEBank_eq : sharedEBank = buildSharedRankGroupBank :=",
        f"  Eq.trans {congr_term} (edgeBank_unfold7 sharedRankGroupLeaf).symm",
        "",
        "#print axioms sharedEBank_eq",
        "end Uniform2754.ChainDetailed.Product.SharedEBank",
        "",
    ]
    modules["src/Uniform2752FinalPProductEBank.lean"] = "\n".join(asm_lines).encode("utf-8")
    return modules


def emit_gbank_modules_for_q(q):
    """Emit shared per-load GBankQ{q}Defs + GBankQ{q}A + GBankQ{q}B (3 modules, shared across u=16,32)."""
    ns = f"Uniform2754.ChainDetailed.Product.GBankQ{q}"
    defs_lines = [
        "import Uniform2752FinalPProductCellCommon",
        "",
        "/-!",
        "Statement and proofs; built by the lead before landing.",
        "",
        "Generated by `python3 -B -m generators.CandidateProductCells`.",
        "",
        f"Statement first. `eval%`-materialized `guardFeeLeaf {q}` sub-banks `gSub_0..gSub_31` and",
        f"`gBankQ{q}` for Product load `q = {q}` (shared across widths `u = 16` and `u = 32`).",
        f"Namespace `{ns}`.",
        "Status of pieces: definitions only (status (a); verified in `GBankQ"
        f"{q}A` and `GBankQ{q}B`).",
        "-/",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        "set_option Elab.async false",
        "open Uniform2754.ChainDetailed.Product.CellCommon",
    ]
    defs_lines += [
        "",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 1000000",
        f"private abbrev B (i : ℕ) := NatBank.build (guardFeeLeaf {q}) 7 i 32",
    ]
    for b in range(32):
        defs_lines.append(f"def gSub_{b} : NatBank := eval% B {b}")
    g_tree = _emit_bank_tree(lambda b, _s: f"gSub_{b}", 5)
    defs_lines += [
        "",
        f"def gBankQ{q} : NatBank := {g_tree}",
        f"end {ns}",
        "",
    ]

    def _half(lo, hi, suffix):
        h_lines = [
            f"import Uniform2752FinalPProductGBankQ{q}Defs",
            "",
            "/-!",
            "Statement and proofs; built by the lead before landing.",
            "",
            "Generated by `python3 -B -m generators.CandidateProductCells`.",
            "",
            f"Statement first. Kernel-checked `gBankQ{q}` slice equalities `gSub_eq_{lo}`..`gSub_eq_{hi - 1}`",
            f"(`{suffix}` half of the 32 `guardFeeLeaf {q}` sub-banks).",
            f"Namespace `{ns}`.",
            "Status of pieces: pure `NatBank` equalities closed by `decide +kernel` (status (a)).",
            "-/",
            "set_option autoImplicit false",
            "",
            f"namespace {ns}",
            "",
            "set_option Elab.async false",
            "open Uniform2754.ChainDetailed.Product.CellCommon",
            "set_option maxHeartbeats 20000000",
            "set_option maxRecDepth 64000",
            "set_option exponentiation.threshold 100000",
            "",
        ]
        h_lines.append(f"private abbrev G (b : NatBank) (i : ℕ) := b = NatBank.build (guardFeeLeaf {q}) 7 i 32")
        for b in range(lo, hi):
            h_lines.append(f"theorem gSub_eq_{b} : G gSub_{b} {b} := by decide +kernel")
        h_lines.append("")
        h_lines += [
            f"end {ns}",
            "",
        ]
        return "\n".join(h_lines).encode("utf-8")

    return {
        f"src/Uniform2752FinalPProductGBankQ{q}Defs.lean": "\n".join(defs_lines).encode("utf-8"),
        f"src/Uniform2752FinalPProductGBankQ{q}A.lean": _half(0, 16, "first"),
        f"src/Uniform2752FinalPProductGBankQ{q}B.lean": _half(16, 32, "second"),
    }


def _contract_split_depth_for_block(store, j):
    """Choose binary split depth so each contract sub-bank slice has <= MAX_CONTRACT_SHIFTS_PER_SUB shifts."""
    q = store["q"]
    u = store["u"]
    cap_n = store["cap_n"]
    shift_mask3 = store["shift_mask3"]
    edge_groups = store["edge_groups"]
    sh, _ = product.block(j, u)
    n_active_shifts = bin(shift_mask3).count("1") if j == 3 else 1
    tot_shifts = 0
    for cs in store["all_states"]:
        k, x, y, m, older = cs
        for role in range(3):
            first_shift = 0
            if j == 3:
                for cand in range(4):
                    if (shift_mask3 >> cand) & 1:
                        first_shift = cand
                        break
            if active_contract(q, cap_n, shift_mask3, j, k, x, y, m, role, older, first_shift):
                grp = edge_groups.get((sh, role, k, m), [])
                g_sh = sum(1 for _a, _b, wts in grp for wt in wts[1:] if wt > 0)
                tot_shifts += n_active_shifts * g_sh
    full_d = contract_depth(cap_n, j)
    split_d = 0
    while split_d < full_d and tot_shifts > (1 << split_d) * MAX_CONTRACT_SHIFTS_PER_SUB:
        split_d += 1
    return full_d, split_d


def _step_fast_slices_for_block(store, j):
    """Partition state ranks 0..numStates-1 into <=64-state, <=1200-term slices."""
    states = store["all_states"]
    o_terms = store["O_terms"]
    n_states = len(states)
    slices = []
    lo = 0
    cur_terms = 0
    cur_states = 0
    for rnk, s in enumerate(states):
        t_cnt = len(o_terms.get((j, s), ()))
        if cur_states > 0 and (
            cur_states >= MAX_STEP_STATES_PER_SLICE
            or (cur_terms > 0 and cur_terms + t_cnt > MAX_STEP_TERMS_PER_SLICE)
        ):
            slices.append((lo, rnk))
            lo = rnk
            cur_terms = t_cnt
            cur_states = 1
        else:
            cur_terms += t_cnt
            cur_states += 1
    slices.append((lo, n_states))
    return slices


def _literal_rad_cases(tag, rad_map):
    by_j = defaultdict(lambda: defaultdict(list))
    for (j, k, m), val in sorted(rad_map.items()):
        by_j[j][k].append((m, val))
    lines = [
        f"def rawRad{tag} (j k m : ℕ) : ℕ :=",
        "  match j with",
    ]
    for j in sorted(by_j.keys()):
        lines.append(f"  | {j} =>")
        lines.append("      match k with")
        for k in sorted(by_j[j].keys()):
            lines.append(f"      | {k} =>")
            lines.append("          match m with")
            for m, val in by_j[j][k]:
                lines.append(f"          | {m} => 0x{val:x}")
            lines.append("          | _ => 0")
        lines.append("      | _ => 0")
    lines.append("  | _ => 0")
    return lines


def _packed_rad_cases(tag, rad_map):
    """Reproduce the six direct banks using deltas of the flattened coordinates."""
    alphabet = "".join(chr(i) for i in range(35, 127) if i not in (44, 45, 92))

    def digits(n):
        if n < 0:
            raise ValueError("negative bank digit input")
        out = []
        while True:
            n, d = divmod(n, 89)
            out.append(alphabet[d])
            if not n:
                return "".join(reversed(out))

    prev = 0
    fields = []
    for (j, k, m), value in sorted(rad_map.items()):
        if not (0 <= j <= 10 and 0 <= k <= 8 and 0 <= m < 32):
            raise ValueError(f"invalid radius index {(j, k, m)}")
        idx = (j * 9 + k) * 32 + m
        fields.extend((digits(idx - prev), digits(value)))
        prev = idx
    payload = ",".join(fields)
    return f"""private def decB89 (s : String) : ℕ :=
  s.toList.foldl (fun a c => a * 89 + (let n := c.toNat; if n < 44 then n - 35 else if n < 92 then n - 37 else n - 38)) 0

private def decPairs : ℕ → List String → List (ℕ × ℕ)
  | prev, dk :: v :: rest => let k := prev + decB89 dk; (k, decB89 v) :: decPairs k rest
  | _, _ => []

private def buildRawRadBank (s : String) : NatBank :=
  let tbl := decPairs 0 (s.splitOn ",")
  NatBank.build (fun idx => match tbl.find? (fun p => p.1 == idx) with | some p => p.2 | none => 0) 12 0 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def rawRadBank : NatBank := eval% buildRawRadBank "{payload}"

def rawRad{tag} (j k m : ℕ) : ℕ :=
  if j ≤ 10 ∧ k ≤ 8 ∧ m < 32 then rawRadBank.get ((j * 9 + k) * 32 + m) else 0""".splitlines()


def _emit_rad_bank_defs(tag, rad_map):
    """Emit the raw radii, depth-12 bank and constant-time lookup."""
    cases = (_packed_rad_cases if tag in {"7_16", "8_16", "9_32", "10_32", "11_32", "26_32"}
             else _literal_rad_cases)
    lines = [
        f"/-- 244-bit scalar escape radii `radius[j, k, m]` (`k ≤ 8`, all `m ≤ q - k`) at `{tag}`. -/",
        *cases(tag, rad_map),
    ]
    lines += [
        "",
        f"def radLeaf{tag} (idx : ℕ) : ℕ :=",
        "  if idx ≥ 352 * 9 then 0 else",
        "  let m := idx % 32",
        "  let jk := idx / 32",
        f"  rawRad{tag} (jk / 9) (jk % 9) m",
        "",
        f"def buildRadBank{tag} : NatBank := NatBank.build radLeaf{tag} 12 0 1",
    ]
    for b in range(16):
        lines += [
            "",
            "set_option maxHeartbeats 0 in",
            "set_option maxRecDepth 1000000 in",
            f"def radSub_{b} : NatBank := eval% NatBank.build radLeaf{tag} 8 {b} 16",
        ]
    r_tree = _emit_bank_tree(lambda b, _s: f"radSub_{b}", 4)
    lines += [
        "",
        f"def radBank{tag} : NatBank := {r_tree}",
        "",
        f"def rad{tag} (j k m : ℕ) : ℕ :=",
        f"  if j ≤ 10 ∧ k ≤ 8 ∧ m < 32 then radBank{tag}.get ((j * 9 + k) * 32 + m) else 0",
    ]
    return lines


def _emit_rad_bank_eq_proof(tag):
    """Emit 16 slice kernel checks and zero-rw assembly of radBank{tag}_eq."""
    lines = []
    for b in range(16):
        lines.append(
            f"private theorem radSub_eq_{b} : radSub_{b} = "
            f"NatBank.build radLeaf{tag} 8 {b} 16 := by decide +kernel"
        )
    r_unfold = _emit_bank_tree(lambda b, s: f"(NatBank.build f 8 {b} {s})", 4)
    r_congr = _emit_congr_tree(lambda b, _s: f"radSub_eq_{b}", "natBank_bit_eq", 4)
    lines += [
        "private theorem natBank_unfold4 (f : ℕ → ℕ) :",
        f"    NatBank.build f 12 0 1 = {r_unfold} := rfl",
        "",
        f"theorem radBank{tag}_eq : radBank{tag} = buildRadBank{tag} :=",
        f"  Eq.trans {r_congr} (natBank_unfold4 radLeaf{tag}).symm",
        "",
    ]
    return lines


def _cell_sources(modules):
    """Keep the checked declarations, omitting diagnostic prints in Step and Data modules."""
    return {
        path: data if path.endswith("Defs.lean") else b"".join(
            line for line in data.splitlines(keepends=True) if not line.startswith(b"#print axioms ")
        )
        for path, data in modules.items()
    }


def emit_cell_modules(store):
    """Emit one Product cell's modules, Step modules in compact form (`CompactCell`)."""
    return _cell_sources(compact_cell.compact_cell_modules(_emit_cell_modules_raw(store)))


def _emit_cell_modules_raw(store):
    """Emit the 5 Lean modules (Defs, StepA, StepB, StepC, Data) for one Product cell (q, u)."""
    q = store["q"]
    u = store["u"]
    cap_n = store["cap_n"]
    shift_mask3 = store["shift_mask3"]
    n_states = len(store["all_states"])
    tag = f"{q}_{u}"
    k_idx = 0 if u == 16 else 1
    i_idx = q - 1
    ns = f"Uniform2754.ChainDetailed.Product.Cell{tag}"
    g_ns = f"Uniform2754.ChainDetailed.Product.GBankQ{q}"
    has_scalar = q >= 9

    open_note = (
        f"`Cst : Reentry.PPage` and named scalar root hypothesis "
        f"`hscalar : ScalarRootBound {k_idx} ν Z L{tag}` for roots `k' = j.val + 1 ≥ 9` (`¬ (j.val < 8)`)"
        if has_scalar
        else "`Cst : Reentry.PPage` (all roots `1..q` satisfy `q ≤ 8`, so `ScalarRootBound` is not needed)"
    )

    # 1. Defs.lean
    defs_lines = [
        "import Uniform2752FinalPProductCellCommon",
        "import Uniform2752FinalPProductEBankDefs",
        f"import Uniform2752FinalPProductGBankQ{q}Defs",
        "",
        "/-!",
        "Statement and proofs; built by the lead before landing.",
        "",
        "Generated by `python3 -B -m generators.CandidateProductCells`.",
        "",
        f"Statement first. Per-cell parameters (`rad{tag}`, `quota{tag}`"
        + (f", `scalar0_{tag}`" if has_scalar else "")
        + f"), `eval%` block banks `bank11_{tag}..bank0_{tag}`, and symbolic store",
        f"`(V{tag}, O{tag}, G{tag})` for Product cell `(q, u) = ({q}, {u})`",
        f"(`k = {k_idx} : Fin 3`, `i = {i_idx} : Fin 28`).",
        f"Namespace `{ns}`.",
        "Status of pieces:",
        "* definitions only (status (a)): kernel verification of `bank11..bank0` lives in",
        f"  `StepA`, `StepB`, `StepC`, and `Data` (each targeting ~8 GB RAM);",
        f"* open inputs at `Data` (status (c), OPEN): {open_note}.",
        "-/",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        "set_option Elab.async false",
        "open Uniform2754.ChainCompact",
        "open Uniform2754.ChainDetailed.Product.CellCommon",
        "open Uniform2754.ChainDetailed.Product.SharedEBank",
        f"open {g_ns}",
        "open Short2755.Primary.RootGame.Alias29",
        "",
        f"abbrev qCellVal : ℕ := {q}",
        f"abbrev uCellVal : ℕ := {u}",
        f"abbrev capNVal : ℕ := {cap_n}",
        f"abbrev shiftMask3Val : ℕ := {shift_mask3}",
        f"abbrev stateBankCell : NatBank := stateByRank{cap_n}",
        "",
        *_emit_rad_bank_defs(tag, emitted_rad_table(store)),
        "",
        f"def quota{tag} : ℕ → List (ℕ × ℕ × ℕ)",
    ]
    for seen in range(q + 1):
        q_wts = product.quota(q, u, seen)
        q_entries = ", ".join(
            f"({sh},{w.numerator},{w.denominator})" for sh, w in enumerate(q_wts) if w
        )
        defs_lines.append(f"  | {seen} => [{q_entries}]")
    defs_lines.append("  | _ => [(0, 1, 1)]")

    if has_scalar:
        defs_lines += [
            "",
            f"/-- 244-bit root scalar values `values[0][k']` for `k' ≥ 9` at `(q, u) = ({q}, {u})`. -/",
            f"def scalar0_{tag} : ℕ → ℕ",
        ]
        for kp in range(9, q + 1):
            val = store["scalar0"][kp]
            defs_lines.append(f"  | {kp} => 0x{val:x}")
        defs_lines.append("  | _ => 0")

    defs_lines += [
        "",
        "set_option maxHeartbeats 0 in",
        "set_option maxRecDepth 1000000 in",
        f"def bank11_{tag} : PairBank := eval%",
        f"  buildGuardBank {q} {cap_n} stateBankCell gBankQ{q} padLoOnes padHiOnes",
    ]
    for j in range(10, -1, -1):
        defs_lines += [
            "",
            "set_option maxHeartbeats 0 in",
            "set_option maxRecDepth 1000000 in",
            f"def bank{j}_{tag} : PairBank := eval%",
            f"  buildStepBankFast {q} {u} {cap_n} {shift_mask3} rad{tag} quota{tag} stateBankCell sharedEBank",
            f"    panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes {j} bank{j + 1}_{tag}",
        ]

    defs_lines += [
        "",
        f"def bankAt{tag} : ℕ → PairBank",
        f"  | 0 => bank0_{tag} | 1 => bank1_{tag} | 2 => bank2_{tag} | 3 => bank3_{tag}",
        f"  | 4 => bank4_{tag} | 5 => bank5_{tag} | 6 => bank6_{tag} | 7 => bank7_{tag}",
        f"  | 8 => bank8_{tag} | 9 => bank9_{tag} | 10 => bank10_{tag} | _ => bank11_{tag}",
        "",
        "noncomputable section",
        "",
        f"/-- `Page` instance `V{tag}` for Product cell `({q}, {u})`. -/",
        f"def V{tag} : ChainDetailed.Page := pageOf {q} {cap_n} bankAt{tag}",
        "",
        f"/-- `Offers` instance `O{tag}` for Product cell `({q}, {u})`. -/",
        f"def O{tag} : Offers := offersOf {q} {u} rad{tag} quota{tag} sharedEBank",
        "",
        f"/-- Guard table `G{tag}` for Product cell `({q}, {u})`. -/",
        f"def G{tag} : Mix.State → ℕ → ℚ := guardOf {q} gBankQ{q}",
        "",
    ]
    if has_scalar:
        defs_lines += [
            f"def L{tag} : Fin {q} → ℕ → ℚ := LRootGe9 {u} {q} V{tag} scalar0_{tag}",
            "",
        ]
    else:
        defs_lines += [
            f"def L{tag} : Fin {q} → ℕ → ℚ := LRootLe8 {u} {q} V{tag}",
            "",
        ]
    defs_lines += [
        "end",
        f"end {ns}",
        "",
    ]

    # Helper to emit a Step module for a subset of blocks j_list (+ optional wf & guard).
    def _emit_step_mod(step_suffix, j_list, include_wf_guard=False):
        imports = [
            f"import Uniform2752FinalPProductCell{tag}Defs",
        ]
        if include_wf_guard:
            imports += [
                f"import Uniform2752FinalPProductGBankQ{q}A",
                f"import Uniform2752FinalPProductGBankQ{q}B",
            ]
        desc_extra = " plus `wf_ok_all` and `guard_ok`" if include_wf_guard else ""
        s_lines = [
            *imports,
            "",
            "/-!",
            "Statement and proofs; built by the lead before landing.",
            "",
            "Generated by `python3 -B -m generators.CandidateProductCells`.",
            "",
            f"Statement first. Contract-memoized `decide +kernel` step verification for blocks",
            f"`j ∈ {{{', '.join(map(str, j_list))}}}`{desc_extra} on Product cell `({q}, {u})`.",
            f"Namespace `{ns}`.",
            "Status of pieces: all theorems in this module are status (a) kernel checks (no open inputs).",
            "-/",
            "set_option autoImplicit false",
            "",
            f"namespace {ns}",
            "",
            "set_option Elab.async false",
            "open Uniform2754.ChainDetailed.Product.CellCommon",
            "open Uniform2754.ChainDetailed.Product.SharedEBank",
            f"open {g_ns}",
            "set_option maxHeartbeats 20000000",
            "set_option maxRecDepth 64000",
            "set_option exponentiation.threshold 100000",
            "",
        ]
        axiom_targets = []
        for j in j_list:
            full_d, split_d = _contract_split_depth_for_block(store, j)
            sub_d = full_d - split_d
            n_subs = 1 << split_d
            leaf_expr = (
                f"(contractLeaf {q} {u} {cap_n} {shift_mask3} {j} "
                f"stateBankCell sharedEBank panelOnes panelMask bank{j + 1}_{tag})"
            )
            if split_d == 0:
                s_lines += [
                    "set_option maxHeartbeats 0 in",
                    "set_option maxRecDepth 1000000 in",
                    f"private def cBank_{j} : PairBank := eval% PairBank.build {leaf_expr} {full_d} 0 1",
                    "",
                    f"private theorem cBank_{j}_eq : cBank_{j} =",
                    f"    buildContractBank {q} {u} {cap_n} {shift_mask3} {j} stateBankCell sharedEBank",
                    f"      panelOnes panelMask bank{j + 1}_{tag} := by decide +kernel",
                    "",
                ]
            else:
                for b in range(n_subs):
                    s_lines += [
                        "set_option maxHeartbeats 0 in",
                        "set_option maxRecDepth 1000000 in",
                        f"private def cSub_{j}_{b} : PairBank := eval% PairBank.build {leaf_expr} {sub_d} {b} {n_subs}",
                    ]
                c_tree = _emit_bank_tree(
                    lambda b, _s, jj=j: f"cSub_{jj}_{b}", split_d, ctor_str="PairBank.mkBit"
                )
                s_lines += [
                    "",
                    f"private def cBank_{j} : PairBank := {c_tree}",
                    "",
                ]
                for b in range(n_subs):
                    s_lines.append(
                        f"private theorem cSub_eq_{j}_{b} : cSub_{j}_{b} = "
                        f"PairBank.build {leaf_expr} {sub_d} {b} {n_subs} := by decide +kernel"
                    )
                unfold_rhs = _emit_bank_tree(
                    lambda b, st, sd=sub_d: f"(PairBank.build f {sd} {b} {st})",
                    split_d,
                    ctor_str="PairBank.mkBit",
                )
                congr_t = _emit_congr_tree(
                    lambda b, _s, jj=j: f"cSub_eq_{jj}_{b}", "pairBank_mkBit_eq", split_d
                )
                s_lines += [
                    "",
                    f"private theorem cBank_unfold_{j} (f : ℕ → ℕ × ℕ) :",
                    f"    PairBank.build f {full_d} 0 1 = {unfold_rhs} := rfl",
                    "",
                    f"private theorem cBank_{j}_eq : cBank_{j} =",
                    f"    buildContractBank {q} {u} {cap_n} {shift_mask3} {j} stateBankCell sharedEBank",
                    f"      panelOnes panelMask bank{j + 1}_{tag} :=",
                    f"  Eq.trans {congr_t} (cBank_unfold_{j} {leaf_expr}).symm",
                    "",
                ]

            # Contract metadata check (1 tiny check per block j).
            meta_hi = 3 * n_states
            s_lines.append(
                f"private theorem cMeta_ok_{j} : checkRange 0 {meta_hi} "
                f"(checkContractMeta {q} {u} {cap_n} {j} stateBankCell sharedEBank) = true := by decide +kernel"
            )

            # Fast step slices for block j.
            f_slices = _step_fast_slices_for_block(store, j)
            f_names = []
            for sl_idx, (lo, hi) in enumerate(f_slices):
                fn = f"step_fast_{j}_{sl_idx}"
                f_names.append(fn)
                s_lines.append(
                    f"private theorem {fn} : checkRange {lo} {hi} "
                    f"(checkStepFast {q} {u} {cap_n} {shift_mask3} rad{tag} quota{tag} "
                    f"stateBankCell panelOnes {j} cBank_{j} bank{j}_{tag}) = true := by decide +kernel"
                )
            joined_fast = _emit_join_chain(f_names)
            s_lines += [
                f"private theorem step_fast_{j} : checkRange 0 {n_states} "
                f"(checkStepFast {q} {u} {cap_n} {shift_mask3} rad{tag} quota{tag} "
                f"stateBankCell panelOnes {j} cBank_{j} bank{j}_{tag}) = true :=",
                f"  {joined_fast}",
                "",
                f"theorem step_block_{j} : checkRange 0 {n_states} "
                f"(checkStepAt {q} {u} {cap_n} rad{tag} quota{tag} stateBankCell sharedEBank "
                f"panelOnes panelMask {j} bank{j}_{tag} bank{j + 1}_{tag}) = true :=",
                f"  checkStepFast_to_checkStep {q} {u} {cap_n} {shift_mask3} rad{tag} quota{tag} "
                f"stateBankCell sharedEBank {j} cBank_{j} bank{j}_{tag} bank{j + 1}_{tag} "
                f"checkRankInv{cap_n}_ok cBank_{j}_eq cMeta_ok_{j} step_fast_{j}",
                "",
            ]
            axiom_targets.append(f"step_block_{j}")

        if include_wf_guard:
            # Assemble gBankQ{q}_eq and radBank{tag}_eq via zero-rw congruence trees.
            g_unfold = _emit_bank_tree(lambda b, s: f"(NatBank.build f 7 {b} {s})", 5)
            g_congr = _emit_congr_tree(lambda b, _s: f"gSub_eq_{b}", "natBank_bit_eq", 5)
            s_lines += [
                "private theorem natBank_unfold5 (f : ℕ → ℕ) :",
                f"    NatBank.build f 12 0 1 = {g_unfold} := rfl",
                "",
                f"theorem gBankQ{q}_eq : gBankQ{q} = buildGuardFeeBank {q} :=",
                f"  Eq.trans {g_congr} (natBank_unfold5 (guardFeeLeaf {q})).symm",
                "",
                *_emit_rad_bank_eq_proof(tag),
            ]
            axiom_targets.append(f"gBankQ{q}_eq")
            axiom_targets.append(f"radBank{tag}_eq")

            # Split wf_ok into slices of <= WF_STATES_PER_SLICE states.
            wf_step = WF_STATES_PER_SLICE
            for j in range(12):
                wf_names = []
                pos = 0
                sl_i = 0
                while pos < n_states:
                    nxt = min(n_states, pos + wf_step)
                    wn = f"wf_ok_{j}_{sl_i}"
                    wf_names.append(wn)
                    s_lines.append(
                        f"private theorem {wn} : checkRange {pos} {nxt} "
                        f"(checkWellFormedAt {q} stateBankCell {j} bank{j}_{tag}) = true := by decide +kernel"
                    )
                    pos = nxt
                    sl_i += 1
                s_lines += [
                    f"private theorem wf_ok_{j} : checkRange 0 {n_states} "
                    f"(checkWellFormedAt {q} stateBankCell {j} bank{j}_{tag}) = true :=",
                    f"  {_emit_join_chain(wf_names)}",
                ]
            s_lines += [
                "",
                f"theorem wf_ok_all (j : ℕ) (hj : j ≤ 11) :",
                f"    checkRange 0 {n_states} (checkWellFormedAt {q} stateBankCell j (bankAt{tag} j)) = true := by",
                "  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j",
                *[f"  · exact wf_ok_{j}" for j in range(12)],
                "  · omega",
                "",
            ]
            axiom_targets.append("wf_ok_all")

            # Split guard_ok into slices of <= GUARD_STATES_PER_SLICE states.
            gd_step = GUARD_STATES_PER_SLICE
            gd_names = []
            pos = 0
            sl_i = 0
            while pos < n_states:
                nxt = min(n_states, pos + gd_step)
                gn = f"guard_ok_{sl_i}"
                gd_names.append(gn)
                s_lines.append(
                    f"private theorem {gn} : checkRange {pos} {nxt} "
                    f"(checkGuardAt {q} stateBankCell gBankQ{q} bank11_{tag}) = true := by decide +kernel"
                )
                pos = nxt
                sl_i += 1
            s_lines += [
                "",
                f"theorem guard_ok : checkRange 0 {n_states} "
                f"(checkGuardAt {q} stateBankCell gBankQ{q} bank11_{tag}) = true :=",
                f"  {_emit_join_chain(gd_names)}",
                "",
            ]
            axiom_targets.append("guard_ok")

        for thm in axiom_targets:
            s_lines.append(f"#print axioms {thm}")
        s_lines += [
            f"end {ns}",
            "",
        ]
        return f"src/Uniform2752FinalPProductCell{tag}{step_suffix}.lean", "\n".join(s_lines).encode("utf-8")

    rel_a, bytes_a = _emit_step_mod("StepA", (0, 1, 2, 3), include_wf_guard=False)
    rel_b, bytes_b = _emit_step_mod("StepB", (4, 5, 6, 7), include_wf_guard=False)
    rel_c, bytes_c = _emit_step_mod("StepC", (8, 9, 10), include_wf_guard=True)

    # 5. Data.lean
    data_lines = [
        f"import Uniform2752FinalPProductCell{tag}Defs",
        f"import Uniform2752FinalPProductCell{tag}StepA",
        f"import Uniform2752FinalPProductCell{tag}StepB",
        f"import Uniform2752FinalPProductCell{tag}StepC",
        "import Uniform2752FinalPProductEBank",
        "",
        "/-!",
        "Statement and proofs; built by the lead before landing.",
        "",
        "Generated by `python3 -B -m generators.CandidateProductCells`.",
        "",
        f"Statement first. Assembly of `step_ok_all`, `receipt{tag} : Product.Receipt {q} V{tag} O{tag} G{tag}`,",
        f"and `Reentry.CellTableC {k_idx} {i_idx}` instances `cellTable{tag}Of` / `cellTable{tag}`",
        f"for Product cell `(q, u) = ({q}, {u})` (`k = {k_idx}`, `i = {i_idx}`).",
        f"Namespace `{ns}`.",
        "Status of pieces:",
        f"* checked data and proved properties (status (a)): `step_ok_all`, `receipt{tag}`,",
        f"  `cellTable{tag}Of`, `cellTable{tag}` (with `sharedEBank_eq` and `gBankQ{q}_eq` kernel-checked);",
        f"* open inputs (status (c), OPEN): {open_note},",
        "  plus `hfeeAt`, `M`, `rootCost` at `CellTableC.toData` / `CellTableC.bounds`.",
        "-/",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        "set_option Elab.async false",
        "open Uniform2754.ChainDetailed.Product.CellCommon",
        "open Uniform2754.ChainDetailed.Product.SharedEBank",
        "open Short2755.Primary.RootGame",
        "open Short2755.Primary.RootGame.Alias29",
        "",
        f"theorem step_ok_all (j : ℕ) (hj : j < 11) :",
        f"    checkRange 0 {n_states} (checkStepAt {q} {u} {cap_n} rad{tag} quota{tag}",
        f"      stateBankCell sharedEBank panelOnes panelMask j (bankAt{tag} j) (bankAt{tag} (j + 1))) = true := by",
        "  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j",
        *[f"  · exact step_block_{j}" for j in range(11)],
        "  · omega",
        "",
        "noncomputable section",
        "",
        f"/-- Complete `Receipt` instance for Product cell `(q, u) = ({q}, {u})`. -/",
        f"theorem receipt{tag} : Receipt {q} V{tag} O{tag} G{tag} :=",
        f"  receiptOfCellChecks rfl checkRankInv{cap_n}_ok wf_ok_all step_ok_all guard_ok",
        "",
    ]
    if has_scalar:
        data_lines += [
            f"/-- Generic `Reentry.CellTableC {k_idx} {i_idx}` for Product cell `({q}, {u})`,",
            "    parameterized by `(C, ν, Z, hZ, Cst)` and the status-(c) OPEN scalar root bound",
            f"    `hscalar : ScalarRootBound {k_idx} ν Z L{tag}` on roots `k' = j.val + 1 ≥ 9`. -/",
            f"def cellTable{tag}Of {{C : Type}} [Fintype C]",
            f"    (ν : Fin {q} → Short2755.Primary.RateAudit.Law C)",
            f"    (Z : Fin {q} → C → ℚ) (hZ : ∀ j c, 0 ≤ Z j c)",
            "    (Cst : Reentry.PPage)",
            f"    (hscalar : ScalarRootBound {k_idx} ν Z L{tag}) :",
            f"    Reentry.CellTableC {k_idx} {i_idx} :=",
            f"  cellTableGe9OfReceipt {k_idx} {i_idx} scalar0_{tag} receipt{tag} ν Z hZ Cst hscalar",
            "",
            f"/-- Concrete `Reentry.CellTableC {k_idx} {i_idx}` for Product cell `({q}, {u})`,",
            f"    taking `Cst : Reentry.PPage` and status-(c) OPEN `hscalar : ScalarRootBound {k_idx} (νCell {k_idx}) (ZCell {k_idx}) L{tag}`. -/",
            f"def cellTable{tag} (Cst : Reentry.PPage)",
            f"    (hscalar : ScalarRootBound {k_idx} (νCell {k_idx}) (ZCell {k_idx}) L{tag}) :",
            f"    Reentry.CellTableC {k_idx} {i_idx} :=",
            f"  cellTableGe9FromReceipt {k_idx} {i_idx} scalar0_{tag} receipt{tag} Cst hscalar",
        ]
    else:
        data_lines += [
            f"/-- Generic `Reentry.CellTableC {k_idx} {i_idx}` for Product cell `({q}, {u})`,",
            "    parameterized by `(C, ν, Z, hZ, Cst)`. -/",
            f"def cellTable{tag}Of {{C : Type}} [Fintype C]",
            f"    (ν : Fin {q} → Short2755.Primary.RateAudit.Law C)",
            f"    (Z : Fin {q} → C → ℚ) (hZ : ∀ j c, 0 ≤ Z j c)",
            f"    (Cst : Reentry.PPage) : Reentry.CellTableC {k_idx} {i_idx} :=",
            f"  cellTableLe8OfReceipt {k_idx} {i_idx} (by decide) receipt{tag} ν Z hZ Cst",
            "",
            f"/-- Concrete `Reentry.CellTableC {k_idx} {i_idx}` for Product cell `({q}, {u})`,",
            "    taking `Cst : Reentry.PPage`. -/",
            f"def cellTable{tag} (Cst : Reentry.PPage) : Reentry.CellTableC {k_idx} {i_idx} :=",
            f"  cellTableLe8FromReceipt {k_idx} {i_idx} (by decide) receipt{tag} Cst",
        ]

    data_lines += [
        "",
        "#print axioms step_ok_all",
        f"#print axioms receipt{tag}",
        f"#print axioms cellTable{tag}Of",
        f"#print axioms cellTable{tag}",
        "end",
        f"end {ns}",
        "",
    ]

    return {
        f"src/Uniform2752FinalPProductCell{tag}Defs.lean": "\n".join(defs_lines).encode("utf-8"),
        rel_a: bytes_a,
        rel_b: bytes_b,
        rel_c: bytes_c,
        f"src/Uniform2752FinalPProductCell{tag}Data.lean": "\n".join(data_lines).encode("utf-8"),
    }


def emit_common_v2_module():
    """Emit src/Uniform2752FinalPProductCellCommonV2.lean (ExactOffers + CellTableCV2 bridge)."""
    lines = [
        "import Uniform2752FinalPProductCellCommon",
        "import Uniform2752FinalPProductCellTableCV2",
        "",
        "/-!",
        "Statement and proofs; built by the lead before landing.",
        "",
        "Generated by `python3 -B -m generators.CandidateProductCells`.",
        "",
        "Statement first. Version-2 exact unrounded rational offer mirror `rawOffersExact` and",
        "`exactOffersOf`, unconditional ceiling bridge `rat_ceil_div_eq_ceilDiv_all`, zero-`decide`",
        "rounding identity `roundOffers_exactOffersOf_eq : roundOffers (exactOffersOf ...) = offersOf ...`,",
        "zero-`decide` admissibility bridge `offersOK_of_receipt : Receipt q V (offersOf ...) G → OffersOK q (exactOffersOf ...)`,",
        "and polymorphic `Reentry.CellTableCV2 k i` constructors `cellTableV2{Le8,Ge9}{Of,From}Receipt`.",
        "Namespace `Uniform2754.ChainDetailed.Product.CellCommon`.",
        "Status of pieces:",
        "* definitions and proved properties (status (a)): all definitions, `rat_ceil_div_eq_ceilDiv_all`,",
        "  `rawOffersExact_round`, `roundOffers_exactOffersOf_eq`, `offersOK_of_receipt`, `receiptExactOf`,",
        "  and `cellTableV2{Le8,Ge9}{Of,From}Receipt` (`q ≤ 8` cells take zero open inputs at `CellTableCV2`);",
        "* open inputs (status (c), OPEN): for `q ≥ 9` cells on roots `k' = j.val + 1 ≥ 9` (`¬ (j.val < 8)`),",
        "  `hscalar : ScalarRootBound k ν Z L`, plus `hfeeAt`, `M`, `rootCost` at `CellTableCV2.bounds`.",
        "-/",
        "set_option autoImplicit false",
        "",
        "namespace Uniform2754.ChainDetailed.Product.CellCommon",
        "",
        "set_option Elab.async false",
        "",
        "open Finset",
        "open Uniform2754.ChainCompact",
        "open Short2755.Primary.RootGame",
        "open Short2755.Primary.RateAudit",
        "open Short2755.Primary.RootGame.Alias29",
        "set_option maxHeartbeats 20000000",
        "set_option maxRecDepth 64000",
        "set_option exponentiation.threshold 100000",
        "",
        "abbrev ExactRawTerm := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ",
        "",
        "def roundExactTerm (tm : ExactRawTerm) : RawTerm :=",
        "  (tm.1, tm.2.1, tm.2.2.1, tm.2.2.2.1, ceilDiv tm.2.2.2.2.1 tm.2.2.2.2.2)",
        "",
        "/-- Unrounded `(payNum, payDen)` and `(m, role, older, shift, wtNum, wtDen)` terms",
        "    matching `generators/CandidateProduct.py:240-271` item-for-item (`wt = 2^20 * weight * share * part`). -/",
        "def rawOffersExact (q u : ℕ) (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))",
        "    (j : ℕ) (s : Mix.State) : (ℕ × ℕ) × List ExactRawTerm :=",
        "  let n := q - s.k - s.x - s.y - s.h",
        "  let selP := selectionNum u j n s.w",
        "  let sel := selP.1",
        "  let selDen := selP.2",
        "  let ad := alphaOf u j",
        "  let aNum := ad.1",
        "  let aDen := ad.2",
        "  let prec := 40 + 12 * (10 - j) + 80",
        "  let init : ℕ × ℕ × List ExactRawTerm := (0, 0, [])",
        "  let res := sel.foldl (fun (st : ℕ × ℕ × List ExactRawTerm) z =>",
        "    let t := st.1",
        "    let dropAcc := st.2.1",
        "    let acc := st.2.2",
        "    if z = 0 then (t + 1, dropAcc, acc)",
        "    else",
        "      let inner := (List.range (s.h + 1)).foldl (fun (da : ℕ × List ExactRawTerm) l =>",
        "        let m := t + l",
        "        let rem := s.h - l",
        "        if s.k + m > 8 ∨ m > 4 ∨ q - n + t > 9 then",
        "          let termDrop := z * Nat.choose s.h l * 4 ^ l * 111 ^ rem *",
        "            100 ^ (s.h - rem) * rad j s.k m",
        "          (da.1 + termDrop, da.2)",
        "        else",
        "          let raw : List (ℕ × ℕ × ℕ) :=",
        "            if t = 1 ∧ l = 0 then",
        "              [(0, (n - s.w) * aNum * 40, aDen * 39), (1, s.w * aNum * 40, aDen * 39)]",
        "            else",
        "              let mult := if l ≥ 2 then 4 ^ l else 1",
        "              [(if l = 1 then 2 else 0, z * Nat.choose s.h l * 40 ^ m * mult, selDen * 39 ^ m)]",
        "          let maxW := min q 9 - s.k - s.x - s.y - m",
        "          let chord : List (ℕ × ℕ × ℕ) :=",
        "            if 3 ≤ j ∧ j ≤ 9 ∧ 0 < rem ∧ rem < maxW then",
        "              [(0, maxW - rem, maxW), (maxW, rem, maxW)]",
        "            else [(rem, 1, 1)]",
        "          let mix : List (ℕ × ℕ × ℕ) :=",
        "            if j = 3 then quota (min q (q - n + s.w + t)) else [(0, 1, 1)]",
        "          let tA' := raw.foldl (fun a1 rw0 =>",
        "            if rw0.2.1 = 0 then a1 else",
        "            chord.foldl (fun a2 ch =>",
        "              if ch.2.1 = 0 then a2 else",
        "              mix.foldl (fun a3 mx =>",
        "                if mx.2.1 = 0 then a3 else",
        "                let wtNum := (rw0.2.1 * ch.2.1 * mx.2.1) <<< 20",
        "                let wtDen := rw0.2.2 * ch.2.2 * mx.2.2",
        "                (m, rw0.1, ch.1, mx.1, wtNum, wtDen) :: a3) a2) a1) da.2",
        "          (da.1, tA')) (dropAcc, acc)",
        "      (t + 1, inner.1, inner.2)) init",
        "  let payNum := res.2.1 * 40 ^ n * 111 ^ (2 * (s.x + s.y))",
        "  let payDen := selDen * 100 ^ s.h * 39 ^ n * 100 ^ (2 * (s.x + s.y)) * 2 ^ (244 - prec)",
        "  ((payNum, payDen), res.2.2.reverse)",
        "",
        "private theorem foldl_hom {α β γ : Type} (h : α → β) (f : α → γ → α) (g : β → γ → β)",
        "    (hstep : ∀ a c, h (f a c) = g (h a) c) :",
        "    ∀ (xs : List γ) (a : α), h (xs.foldl f a) = xs.foldl g (h a)",
        "  | [], _ => rfl",
        "  | c :: cs, a => by",
        "      change h (cs.foldl f (f a c)) = cs.foldl g (g (h a) c)",
        "      rw [← hstep a c]",
        "      exact foldl_hom h f g hstep cs (f a c)",
        "",
        "private theorem mix_foldl_round (m role older w1 d1 s1 e1 : ℕ)",
        "    (mix : List (ℕ × ℕ × ℕ)) (a3 : List ExactRawTerm) :",
        "    (mix.foldl (fun acc mx =>",
        "      if mx.2.1 = 0 then acc else",
        "      let wtNum := (w1 * s1 * mx.2.1) <<< 20",
        "      let wtDen := d1 * e1 * mx.2.2",
        "      (m, role, older, mx.1, wtNum, wtDen) :: acc) a3).map roundExactTerm =",
        "    mix.foldl (fun acc mx =>",
        "      if mx.2.1 = 0 then acc else",
        "      let wt := ceilDiv ((w1 * s1 * mx.2.1) <<< 20) (d1 * e1 * mx.2.2)",
        "      (m, role, older, mx.1, wt) :: acc) (a3.map roundExactTerm) := by",
        "  refine foldl_hom (List.map roundExactTerm) _ _ (fun acc mx => ?_) mix a3",
        "  dsimp only",
        "  by_cases h0 : mx.2.1 = 0",
        "  · rw [if_pos h0, if_pos h0] <;> rfl",
        "  · rw [if_neg h0, if_neg h0] <;> rfl",
        "",
        "private theorem chord_foldl_round (m role w1 d1 : ℕ)",
        "    (chord mix : List (ℕ × ℕ × ℕ)) (a2 : List ExactRawTerm) :",
        "    (chord.foldl (fun acc ch =>",
        "      if ch.2.1 = 0 then acc else",
        "      mix.foldl (fun a3 mx =>",
        "        if mx.2.1 = 0 then a3 else",
        "        let wtNum := (w1 * ch.2.1 * mx.2.1) <<< 20",
        "        let wtDen := d1 * ch.2.2 * mx.2.2",
        "        (m, role, ch.1, mx.1, wtNum, wtDen) :: a3) acc) a2).map roundExactTerm =",
        "    chord.foldl (fun acc ch =>",
        "      if ch.2.1 = 0 then acc else",
        "      mix.foldl (fun a3 mx =>",
        "        if mx.2.1 = 0 then a3 else",
        "        let wt := ceilDiv ((w1 * ch.2.1 * mx.2.1) <<< 20) (d1 * ch.2.2 * mx.2.2)",
        "        (m, role, ch.1, mx.1, wt) :: a3) acc) (a2.map roundExactTerm) := by",
        "  refine foldl_hom (List.map roundExactTerm) _ _ (fun acc ch => ?_) chord a2",
        "  dsimp only",
        "  by_cases h0 : ch.2.1 = 0",
        "  · rw [if_pos h0, if_pos h0] <;> rfl",
        "  · rw [if_neg h0, if_neg h0]",
        "    exact mix_foldl_round m role ch.1 w1 d1 ch.2.1 ch.2.2 mix acc",
        "",
        "private theorem raw_foldl_round (m : ℕ)",
        "    (raw chord mix : List (ℕ × ℕ × ℕ)) (a1 : List ExactRawTerm) :",
        "    (raw.foldl (fun acc rw0 =>",
        "      if rw0.2.1 = 0 then acc else",
        "      chord.foldl (fun a2 ch =>",
        "        if ch.2.1 = 0 then a2 else",
        "        mix.foldl (fun a3 mx =>",
        "          if mx.2.1 = 0 then a3 else",
        "          let wtNum := (rw0.2.1 * ch.2.1 * mx.2.1) <<< 20",
        "          let wtDen := rw0.2.2 * ch.2.2 * mx.2.2",
        "          (m, rw0.1, ch.1, mx.1, wtNum, wtDen) :: a3) a2) acc) a1).map roundExactTerm =",
        "    raw.foldl (fun acc rw0 =>",
        "      if rw0.2.1 = 0 then acc else",
        "      chord.foldl (fun a2 ch =>",
        "        if ch.2.1 = 0 then a2 else",
        "        mix.foldl (fun a3 mx =>",
        "          if mx.2.1 = 0 then a3 else",
        "          let wt := ceilDiv ((rw0.2.1 * ch.2.1 * mx.2.1) <<< 20) (rw0.2.2 * ch.2.2 * mx.2.2)",
        "          (m, rw0.1, ch.1, mx.1, wt) :: a3) a2) acc) (a1.map roundExactTerm) := by",
        "  refine foldl_hom (List.map roundExactTerm) _ _ (fun acc rw0 => ?_) raw a1",
        "  dsimp only",
        "  by_cases h0 : rw0.2.1 = 0",
        "  · rw [if_pos h0, if_pos h0] <;> rfl",
        "  · rw [if_neg h0, if_neg h0]",
        "    exact chord_foldl_round m rw0.1 rw0.2.1 rw0.2.2 chord mix acc",
        "",
        "private def mapDA (da : ℕ × List ExactRawTerm) : ℕ × List RawTerm :=",
        "  (da.1, da.2.map roundExactTerm)",
        "",
        "private def mapST (st : ℕ × ℕ × List ExactRawTerm) : ℕ × ℕ × List RawTerm :=",
        "  (st.1, st.2.1, st.2.2.map roundExactTerm)",
        "",
        "theorem rawOffersExact_round (q u : ℕ)",
        "    (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))",
        "    (j : ℕ) (s : Mix.State) :",
        "    ceilDiv (rawOffersExact q u rad quota j s).1.1 (rawOffersExact q u rad quota j s).1.2 =",
        "      (rawOffers q u rad quota j s).1 ∧",
        "    ((rawOffersExact q u rad quota j s).2).map roundExactTerm =",
        "      (rawOffers q u rad quota j s).2 := by",
        "  let n := q - s.k - s.x - s.y - s.h",
        "  let selP := selectionNum u j n s.w",
        "  let sel := selP.1",
        "  let selDen := selP.2",
        "  let ad := alphaOf u j",
        "  let aNum := ad.1",
        "  let aDen := ad.2",
        "  let prec := 40 + 12 * (10 - j) + 80",
        "  let stepInnerE (t z : ℕ) (da : ℕ × List ExactRawTerm) (l : ℕ) : ℕ × List ExactRawTerm :=",
        "    let m := t + l",
        "    let rem := s.h - l",
        "    if s.k + m > 8 ∨ m > 4 ∨ q - n + t > 9 then",
        "      let termDrop := z * Nat.choose s.h l * 4 ^ l * 111 ^ rem *",
        "        100 ^ (s.h - rem) * rad j s.k m",
        "      (da.1 + termDrop, da.2)",
        "    else",
        "      let raw : List (ℕ × ℕ × ℕ) :=",
        "        if t = 1 ∧ l = 0 then",
        "          [(0, (n - s.w) * aNum * 40, aDen * 39), (1, s.w * aNum * 40, aDen * 39)]",
        "        else",
        "          let mult := if l ≥ 2 then 4 ^ l else 1",
        "          [(if l = 1 then 2 else 0, z * Nat.choose s.h l * 40 ^ m * mult, selDen * 39 ^ m)]",
        "      let maxW := min q 9 - s.k - s.x - s.y - m",
        "      let chord : List (ℕ × ℕ × ℕ) :=",
        "        if 3 ≤ j ∧ j ≤ 9 ∧ 0 < rem ∧ rem < maxW then",
        "          [(0, maxW - rem, maxW), (maxW, rem, maxW)]",
        "        else [(rem, 1, 1)]",
        "      let mix : List (ℕ × ℕ × ℕ) :=",
        "        if j = 3 then quota (min q (q - n + s.w + t)) else [(0, 1, 1)]",
        "      let tA' := raw.foldl (fun a1 rw0 =>",
        "        if rw0.2.1 = 0 then a1 else",
        "        chord.foldl (fun a2 ch =>",
        "          if ch.2.1 = 0 then a2 else",
        "          mix.foldl (fun a3 mx =>",
        "            if mx.2.1 = 0 then a3 else",
        "            let wtNum := (rw0.2.1 * ch.2.1 * mx.2.1) <<< 20",
        "            let wtDen := rw0.2.2 * ch.2.2 * mx.2.2",
        "            (m, rw0.1, ch.1, mx.1, wtNum, wtDen) :: a3) a2) a1) da.2",
        "      (da.1, tA')",
        "  let stepInnerR (t z : ℕ) (da : ℕ × List RawTerm) (l : ℕ) : ℕ × List RawTerm :=",
        "    let m := t + l",
        "    let rem := s.h - l",
        "    if s.k + m > 8 ∨ m > 4 ∨ q - n + t > 9 then",
        "      let termDrop := z * Nat.choose s.h l * 4 ^ l * 111 ^ rem *",
        "        100 ^ (s.h - rem) * rad j s.k m",
        "      (da.1 + termDrop, da.2)",
        "    else",
        "      let raw : List (ℕ × ℕ × ℕ) :=",
        "        if t = 1 ∧ l = 0 then",
        "          [(0, (n - s.w) * aNum * 40, aDen * 39), (1, s.w * aNum * 40, aDen * 39)]",
        "        else",
        "          let mult := if l ≥ 2 then 4 ^ l else 1",
        "          [(if l = 1 then 2 else 0, z * Nat.choose s.h l * 40 ^ m * mult, selDen * 39 ^ m)]",
        "      let maxW := min q 9 - s.k - s.x - s.y - m",
        "      let chord : List (ℕ × ℕ × ℕ) :=",
        "        if 3 ≤ j ∧ j ≤ 9 ∧ 0 < rem ∧ rem < maxW then",
        "          [(0, maxW - rem, maxW), (maxW, rem, maxW)]",
        "        else [(rem, 1, 1)]",
        "      let mix : List (ℕ × ℕ × ℕ) :=",
        "        if j = 3 then quota (min q (q - n + s.w + t)) else [(0, 1, 1)]",
        "      let tA' := raw.foldl (fun a1 rw0 =>",
        "        if rw0.2.1 = 0 then a1 else",
        "        chord.foldl (fun a2 ch =>",
        "          if ch.2.1 = 0 then a2 else",
        "          mix.foldl (fun a3 mx =>",
        "            if mx.2.1 = 0 then a3 else",
        "            let wt := ceilDiv ((rw0.2.1 * ch.2.1 * mx.2.1) <<< 20) (rw0.2.2 * ch.2.2 * mx.2.2)",
        "            (m, rw0.1, ch.1, mx.1, wt) :: a3) a2) a1) da.2",
        "      (da.1, tA')",
        "  have hInner : ∀ (t z : ℕ) (da0 : ℕ × List ExactRawTerm),",
        "      mapDA ((List.range (s.h + 1)).foldl (stepInnerE t z) da0) =",
        "      (List.range (s.h + 1)).foldl (stepInnerR t z) (mapDA da0) := by",
        "    intro t z da0",
        "    refine foldl_hom mapDA (stepInnerE t z) (stepInnerR t z) (fun da l => ?_)",
        "      (List.range (s.h + 1)) da0",
        "    dsimp only [stepInnerE, stepInnerR]",
        "    by_cases hdrop : s.k + (t + l) > 8 ∨ t + l > 4 ∨ q - n + t > 9",
        "    · rw [if_pos hdrop, if_pos hdrop] <;> rfl",
        "    · rw [if_neg hdrop, if_neg hdrop]",
        "      exact Prod.ext rfl (raw_foldl_round (t + l) _ _ _ da.2)",
        "  let stepOuterE (st : ℕ × ℕ × List ExactRawTerm) (z : ℕ) : ℕ × ℕ × List ExactRawTerm :=",
        "    let t := st.1",
        "    let dropAcc := st.2.1",
        "    let acc := st.2.2",
        "    if z = 0 then (t + 1, dropAcc, acc)",
        "    else",
        "      let inner := (List.range (s.h + 1)).foldl (stepInnerE t z) (dropAcc, acc)",
        "      (t + 1, inner.1, inner.2)",
        "  let stepOuterR (st : ℕ × ℕ × List RawTerm) (z : ℕ) : ℕ × ℕ × List RawTerm :=",
        "    let t := st.1",
        "    let dropAcc := st.2.1",
        "    let acc := st.2.2",
        "    if z = 0 then (t + 1, dropAcc, acc)",
        "    else",
        "      let inner := (List.range (s.h + 1)).foldl (stepInnerR t z) (dropAcc, acc)",
        "      (t + 1, inner.1, inner.2)",
        "  let initE : ℕ × ℕ × List ExactRawTerm := (0, 0, [])",
        "  let initR : ℕ × ℕ × List RawTerm := (0, 0, [])",
        "  let resE := sel.foldl stepOuterE initE",
        "  let resR := sel.foldl stepOuterR initR",
        "  have hres : mapST resE = resR := by",
        "    exact foldl_hom mapST stepOuterE stepOuterR (fun st z => by",
        "      dsimp only [stepOuterE, stepOuterR]",
        "      by_cases hz : z = 0",
        "      · rw [if_pos hz, if_pos hz] <;> rfl",
        "      · rw [if_neg hz, if_neg hz]",
        "        have hi := hInner st.1 z (st.2.1, st.2.2)",
        "        exact Prod.ext rfl (Prod.ext (congrArg Prod.fst hi) (congrArg Prod.snd hi)))",
        "      sel initE",
        "  have hdrop_eq : resE.2.1 = resR.2.1 := congrArg (fun p => p.2.1) hres",
        "  have hacc_eq : resE.2.2.map roundExactTerm = resR.2.2 := congrArg (fun p => p.2.2) hres",
        "  let payDen := selDen * 100 ^ s.h * 39 ^ n * 100 ^ (2 * (s.x + s.y)) * 2 ^ (244 - prec)",
        "  have hpay_eq :",
        "      ceilDiv (resE.2.1 * 40 ^ n * 111 ^ (2 * (s.x + s.y))) payDen =",
        "      ceilDiv (resR.2.1 * 40 ^ n * 111 ^ (2 * (s.x + s.y))) payDen :=",
        "    congrArg (fun d => ceilDiv (d * 40 ^ n * 111 ^ (2 * (s.x + s.y))) payDen) hdrop_eq",
        "  have hrev_eq : resE.2.2.reverse.map roundExactTerm = resR.2.2.reverse := by",
        "    rw [List.map_reverse, hacc_eq]",
        "  exact ⟨hpay_eq, hrev_eq⟩",
        "",
        "/-! ### Exact Rational Ceiling Bridge and Zero-`decide` `ExactOffers` / `CellTableCV2` Constructors -/",
        "",
        "open scoped Classical",
        "noncomputable section",
        "",
        "/-- Unconditional equality `((⌈(A : ℚ) / (B : ℚ)⌉ : ℤ) : ℚ) = (ceilDiv A B : ℚ)` for all `A, B : ℕ`. -/",
        "theorem rat_ceil_div_eq_ceilDiv_all (A B : ℕ) :",
        "    ((⌈(A : ℚ) / (B : ℚ)⌉ : ℤ) : ℚ) = (ceilDiv A B : ℚ) := by",
        "  rcases Nat.eq_zero_or_pos B with rfl | hB",
        "  · have hd : ceilDiv A 0 = 0 := by simp [ceilDiv]",
        "    have hq0 : (A : ℚ) / ((0 : ℕ) : ℚ) = 0 := by simp",
        "    have hc0 : ⌈(0 : ℚ)⌉ = (0 : ℤ) := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩",
        "    rw [hd, hq0, hc0]",
        "    norm_num",
        "  · rcases Nat.eq_zero_or_pos A with rfl | hA",
        "    · have hd : ceilDiv 0 B = 0 := by",
        "        unfold ceilDiv",
        "        exact Nat.div_eq_of_lt (by omega)",
        "      have hq0 : ((0 : ℕ) : ℚ) / (B : ℚ) = 0 := by simp",
        "      have hc0 : ⌈(0 : ℚ)⌉ = (0 : ℤ) := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩",
        "      rw [hd, hq0, hc0]",
        "      norm_num",
        "    · have hle : A ≤ B * ceilDiv A B := by",
        "        have he := Nat.div_add_mod (A + B - 1) B",
        "        have hz := Nat.mod_lt (A + B - 1) hB",
        "        unfold ceilDiv",
        "        omega",
        "      have hpos : 0 < ceilDiv A B := by",
        "        rcases Nat.eq_zero_or_pos (ceilDiv A B) with h0 | hp",
        "        · rw [h0, Nat.mul_zero] at hle",
        "          omega",
        "        · exact hp",
        "      obtain ⟨k, hk⟩ : ∃ k, ceilDiv A B = k + 1 := ⟨ceilDiv A B - 1, by omega⟩",
        "      have hlt : B * k < A := by",
        "        have he := Nat.div_add_mod (A + B - 1) B",
        "        have hce : (A + B - 1) / B = k + 1 := by simpa [ceilDiv] using hk",
        "        have hmul : B * (k + 1) = B * k + B := by ring",
        "        rw [hce, hmul] at he",
        "        omega",
        "      have hBq : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB",
        "      have hc : ⌈(A : ℚ) / (B : ℚ)⌉ = ((k + 1 : ℕ) : ℤ) := by",
        "        rw [Int.ceil_eq_iff]",
        "        constructor",
        "        · rw [lt_div_iff₀ hBq]",
        "          have hltQ : ((B * k : ℕ) : ℚ) < (A : ℚ) := by exact_mod_cast hlt",
        "          push_cast at hltQ",
        "          have heq1 : ((((k + 1 : ℕ) : ℤ) : ℚ) - 1) * (B : ℚ) = (B : ℚ) * (k : ℚ) := by",
        "            push_cast; ring",
        "          rw [heq1]",
        "          exact hltQ",
        "        · rw [div_le_iff₀ hBq]",
        "          rw [hk] at hle",
        "          have hleQ : (A : ℚ) ≤ ((B * (k + 1) : ℕ) : ℚ) := by exact_mod_cast hle",
        "          push_cast at hleQ",
        "          have heq2 : ((((k + 1 : ℕ) : ℤ) : ℚ)) * (B : ℚ) = (B : ℚ) * ((k : ℚ) + 1) := by",
        "            push_cast; ring",
        "          rw [heq2]",
        "          exact hleQ",
        "      rw [hc, hk]",
        "      push_cast",
        "      rfl",
        "",
        "def mkExactItemOf (eBank : EdgeBank) (sh : ℕ) (s : Mix.State) (tm : ExactRawTerm) : Item where",
        "  wt := (tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)",
        "  shift := tm.2.2.2.1",
        "  succ := (eBank.get (groupIdx sh tm.2.1 s.k tm.1)).map fun e =>",
        "    (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e, edgeVec e)",
        "",
        "/-- Exact unrounded `ExactOffers` built directly from `rawOffersExact`. -/",
        "def exactOffersOf (q u : ℕ) (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))",
        "    (eBank : EdgeBank) : ExactOffers where",
        "  exactPayment j s :=",
        "    let p := (rawOffersExact q u rad quota j s).1",
        "    (p.1 : ℚ) / (p.2 : ℚ)",
        "  exactItems j s :=",
        "    (rawOffersExact q u rad quota j s).2.map (mkExactItemOf eBank (shapeOf u j) s)",
        "",
        "theorem mkExactItemOf_round (eBank : EdgeBank) (sh : ℕ) (s : Mix.State) (tm : ExactRawTerm) :",
        "    { mkExactItemOf eBank sh s tm with",
        "      wt := ((⌈(mkExactItemOf eBank sh s tm).wt⌉ : ℤ) : ℚ) } =",
        "    mkItemOf eBank sh s (roundExactTerm tm) := by",
        "  unfold mkExactItemOf mkItemOf roundExactTerm",
        "  dsimp only",
        "  rw [rat_ceil_div_eq_ceilDiv_all]",
        "",
        "/-- Zero-`decide` identity pinning `roundOffers (exactOffersOf ...)` to `offersOf ...`. -/",
        "theorem roundOffers_exactOffersOf_eq (q u : ℕ)",
        "    (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ)) (eBank : EdgeBank) :",
        "    roundOffers (exactOffersOf q u rad quota eBank) = offersOf q u rad quota eBank := by",
        "  have hpay : (fun j s =>",
        "      ((⌈((rawOffersExact q u rad quota j s).1.1 : ℚ) /",
        "         ((rawOffersExact q u rad quota j s).1.2 : ℚ)⌉ : ℤ) : ℚ)) =",
        "      (fun j s => ((rawOffers q u rad quota j s).1 : ℚ)) := by",
        "    funext j s",
        "    rw [rat_ceil_div_eq_ceilDiv_all, (rawOffersExact_round q u rad quota j s).1]",
        "  have hitems : (fun j s =>",
        "      ((rawOffersExact q u rad quota j s).2.map (mkExactItemOf eBank (shapeOf u j) s)).map",
        "        (fun it => { it with wt := ((⌈it.wt⌉ : ℤ) : ℚ) })) =",
        "      (fun j s => (rawOffers q u rad quota j s).2.map (mkItemOf eBank (shapeOf u j) s)) := by",
        "    funext j s",
        "    rw [List.map_map]",
        "    have hcomp : ((fun it : Item => { it with wt := ((⌈it.wt⌉ : ℤ) : ℚ) }) ∘",
        "        mkExactItemOf eBank (shapeOf u j) s) =",
        "        (mkItemOf eBank (shapeOf u j) s ∘ roundExactTerm) := by",
        "      funext tm",
        "      exact mkExactItemOf_round eBank (shapeOf u j) s tm",
        "    rw [hcomp, ← List.map_map, (rawOffersExact_round q u rad quota j s).2]",
        "  exact congrArg₂ Offers.mk hpay hitems",
        "",
        "/-- Zero-`decide` derivation of `OffersOK q (exactOffersOf ...)` from `Receipt.wt`. -/",
        "theorem offersOK_of_receipt {q u : ℕ}",
        "    {rad : ℕ → ℕ → ℕ → ℕ} {quota : ℕ → List (ℕ × ℕ × ℕ)}",
        "    {eBank : EdgeBank} {V : ChainDetailed.Page} {G : Mix.State → ℕ → ℚ}",
        "    (R : Receipt q V (offersOf q u rad quota eBank) G) :",
        "    OffersOK q (exactOffersOf q u rad quota eBank) := by",
        "  intro j hj s hs",
        "  refine ⟨?_, ?_⟩",
        "  · unfold exactOffersOf",
        "    dsimp only",
        "    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)",
        "  · intro it hit",
        "    unfold exactOffersOf at hit",
        "    dsimp only at hit",
        "    rw [List.mem_map] at hit",
        "    rcases hit with ⟨tm, htm, rfl⟩",
        "    refine ⟨?_, ?_⟩",
        "    · unfold mkExactItemOf",
        "      dsimp only",
        "      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)",
        "    · have htm_r : roundExactTerm tm ∈ (rawOffers q u rad quota j s).2 := by",
        "        rw [← (rawOffersExact_round q u rad quota j s).2]",
        "        exact List.mem_map.mpr ⟨tm, htm, rfl⟩",
        "      have hit_r : mkItemOf eBank (shapeOf u j) s (roundExactTerm tm) ∈",
        "          (offersOf q u rad quota eBank).items j s := by",
        "        unfold offersOf",
        "        dsimp only",
        "        exact List.mem_map.mpr ⟨roundExactTerm tm, htm_r, rfl⟩",
        "      exact (R.wt j hj s hs _ hit_r).2",
        "",
        "theorem receiptExactOf {q u : ℕ}",
        "    {rad : ℕ → ℕ → ℕ → ℕ} {quota : ℕ → List (ℕ × ℕ × ℕ)}",
        "    {eBank : EdgeBank} {V : ChainDetailed.Page} {G : Mix.State → ℕ → ℚ}",
        "    (R0 : Receipt q V (offersOf q u rad quota eBank) G) :",
        "    Receipt q V (roundOffers (exactOffersOf q u rad quota eBank)) G := by",
        "  rw [roundOffers_exactOffersOf_eq]",
        "  exact R0",
        "",
        "def cellTableV2Le8OfReceipt (k : Fin 3) (i : Fin 28) {q u : ℕ} (hq8 : q ≤ 8)",
        "    {rad : ℕ → ℕ → ℕ → ℕ} {quota : ℕ → List (ℕ × ℕ × ℕ)} {eBank : EdgeBank}",
        "    {V : ChainDetailed.Page} {G : Mix.State → ℕ → ℚ}",
        "    (R0 : Receipt q V (offersOf q u rad quota eBank) G) {C : Type} [Fintype C]",
        "    (ν : Fin q → Short2755.Primary.RateAudit.Law C)",
        "    (Z : Fin q → C → ℚ) (hZ : ∀ j c, 0 ≤ Z j c) : Reentry.CellTableCV2 k i where",
        "  ι := Fin q",
        "  C := C",
        "  finι := inferInstance",
        "  finC := inferInstance",
        "  w := wRoot (Event.width k) q",
        "  ν := ν",
        "  Z := Z",
        "  L := LRootLe8 (Event.width k) q V",
        "  a := aOf k",
        "  b := bOf k",
        "  t16 := t16Of k",
        "  hw0 := hw0Root (Event.width k) q",
        "  hZ := hZ",
        "  ha := haOf k",
        "  hb := hbOf k",
        "  hab := habOf k",
        "  ht := ht16Of k",
        "  hwid := hwidOf k",
        "  q := q",
        "  V := V",
        "  Oe := exactOffersOf q u rad quota eBank",
        "  hOe := offersOK_of_receipt R0",
        "  G := G",
        "  R := receiptExactOf R0",
        "  st := fun _ => True",
        "  rs := rsRoot",
        "  sc := scRoot (Event.width k) q",
        "  hroot := fun j _ => hroot_of_lt8 j (lt_of_lt_of_le j.isLt hq8)",
        "  hsc := fun j _ => hscRoot (Event.width k) q j",
        "  hL := fun _ _ _ => rfl",
        "  scalarLane := fun _ h => (h trivial).elim",
        "",
        "def cellTableV2Le8FromReceipt (k : Fin 3) (i : Fin 28) {q u : ℕ} (hq8 : q ≤ 8)",
        "    {rad : ℕ → ℕ → ℕ → ℕ} {quota : ℕ → List (ℕ × ℕ × ℕ)} {eBank : EdgeBank}",
        "    {V : ChainDetailed.Page} {G : Mix.State → ℕ → ℚ}",
        "    (R0 : Receipt q V (offersOf q u rad quota eBank) G) : Reentry.CellTableCV2 k i :=",
        "  cellTableV2Le8OfReceipt k i hq8 R0 (νCell k) (ZCell k) (hZCell k)",
        "",
        "def cellTableV2Ge9OfReceipt (k : Fin 3) (i : Fin 28) {q u : ℕ} (scalar0 : ℕ → ℕ)",
        "    {rad : ℕ → ℕ → ℕ → ℕ} {quota : ℕ → List (ℕ × ℕ × ℕ)} {eBank : EdgeBank}",
        "    {V : ChainDetailed.Page} {G : Mix.State → ℕ → ℚ}",
        "    (R0 : Receipt q V (offersOf q u rad quota eBank) G) {C : Type} [Fintype C]",
        "    (ν : Fin q → Short2755.Primary.RateAudit.Law C)",
        "    (Z : Fin q → C → ℚ) (hZ : ∀ j c, 0 ≤ Z j c)",
        "    (hscalar : ScalarRootBound k ν Z (LRootGe9 (Event.width k) q V scalar0)) :",
        "    Reentry.CellTableCV2 k i where",
        "  ι := Fin q",
        "  C := C",
        "  finι := inferInstance",
        "  finC := inferInstance",
        "  w := wRoot (Event.width k) q",
        "  ν := ν",
        "  Z := Z",
        "  L := LRootGe9 (Event.width k) q V scalar0",
        "  a := aOf k",
        "  b := bOf k",
        "  t16 := t16Of k",
        "  hw0 := hw0Root (Event.width k) q",
        "  hZ := hZ",
        "  ha := haOf k",
        "  hb := hbOf k",
        "  hab := habOf k",
        "  ht := ht16Of k",
        "  hwid := hwidOf k",
        "  q := q",
        "  V := V",
        "  Oe := exactOffersOf q u rad quota eBank",
        "  hOe := offersOK_of_receipt R0",
        "  G := G",
        "  R := receiptExactOf R0",
        "  st := fun j : Fin q => j.val < 8",
        "  rs := rsRoot",
        "  sc := scRoot (Event.width k) q",
        "  hroot := fun j hj => hroot_of_lt8 j hj",
        "  hsc := fun j _ => hscRoot (Event.width k) q j",
        "  hL := fun j hj _ => if_pos hj",
        "  scalarLane := scalarLane_of_bound k ν Z hZ",
        "    (LRootGe9 (Event.width k) q V scalar0) (t16Of k) (ht16Of k)",
        "    (fun j hj r => by unfold LRootGe9; rw [if_neg hj, if_neg hj])",
        "    hscalar",
        "",
        "def cellTableV2Ge9FromReceipt (k : Fin 3) (i : Fin 28) {q u : ℕ} (scalar0 : ℕ → ℕ)",
        "    {rad : ℕ → ℕ → ℕ → ℕ} {quota : ℕ → List (ℕ × ℕ × ℕ)} {eBank : EdgeBank}",
        "    {V : ChainDetailed.Page} {G : Mix.State → ℕ → ℚ}",
        "    (R0 : Receipt q V (offersOf q u rad quota eBank) G)",
        "    (hscalar : ScalarRootBound k (νCell k) (ZCell k)",
        "      (LRootGe9 (Event.width k) q V scalar0)) :",
        "    Reentry.CellTableCV2 k i :=",
        "  cellTableV2Ge9OfReceipt k i scalar0 R0 (νCell k) (ZCell k) (hZCell k) hscalar",
        "",
        "#print axioms rat_ceil_div_eq_ceilDiv_all",
        "#print axioms rawOffersExact_round",
        "#print axioms roundOffers_exactOffersOf_eq",
        "#print axioms offersOK_of_receipt",
        "#print axioms cellTableV2Le8FromReceipt",
        "#print axioms cellTableV2Ge9FromReceipt",
        "end",
        "end Uniform2754.ChainDetailed.Product.CellCommon",
        "",
    ]
    return {"src/Uniform2752FinalPProductCellCommonV2.lean": "\n".join(lines).encode("utf-8")}


def emit_v2_upgrade_module(q, u):
    """Emit additive zero-decide V2 wrapper for q <= 8 CellTableC modules from batch a46."""
    if q > 8:
        raise ValueError(f"emit_v2_upgrade_module is only for q <= 8 cells, got ({q}, {u})")
    tag = f"{q}_{u}"
    k_idx = 0 if u == 16 else 1
    i_idx = q - 1
    ns = f"Uniform2754.ChainDetailed.Product.Cell{tag}"
    r_ascr = (
        f"(receipt{tag} : Receipt {q} V{tag} "
        f"(offersOf {q} {u} rad{tag} quota{tag} sharedEBank) G{tag})"
    )
    lines = [
        "import Uniform2752FinalPProductCellCommonV2",
        f"import Uniform2752FinalPProductCell{tag}Data",
        "",
        "/-!",
        "Statement and proofs; built by the lead before landing.",
        "",
        "Generated by `python3 -B -m generators.CandidateProductCells`.",
        "",
        f"Statement first. Exact unrounded rational offers `Oe{tag} : Product.ExactOffers`,",
        f"rounding identity `roundOffers_Oe{tag} : roundOffers Oe{tag} = O{tag}`,",
        f"admissibility `hOe{tag} : OffersOK {q} Oe{tag}`, exact-pinned receipt",
        f"`receiptV2_{tag} : Product.Receipt {q} V{tag} (roundOffers Oe{tag}) G{tag}`,",
        f"and `Reentry.CellTableCV2 {k_idx} {i_idx}` instances `cellTableV2_{tag}Of` /",
        f"`cellTableV2_{tag}` for Product cell `(q, u) = ({q}, {u})` (`k = {k_idx}`, `i = {i_idx}`).",
        f"Namespace `{ns}`.",
        "Status of pieces: all declarations in this module are status (a) (zero open inputs at",
        "`CellTableCV2`; `hfeeAt`, `M`, `rootCost` enter at `CellTableCV2.bounds`).",
        "-/",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        "set_option Elab.async false",
        "open Uniform2754.ChainDetailed.Product.CellCommon",
        "open Uniform2754.ChainDetailed.Product.SharedEBank",
        "open Short2755.Primary.RootGame",
        "open Short2755.Primary.RootGame.Alias29",
        "",
        "noncomputable section",
        "",
        f"/-- Unrounded rational offers `Oe{tag}` for Product cell `({q}, {u})`. -/",
        f"def Oe{tag} : ExactOffers := exactOffersOf {q} {u} rad{tag} quota{tag} sharedEBank",
        "",
        f"theorem roundOffers_Oe{tag} : roundOffers Oe{tag} = O{tag} :=",
        f"  roundOffers_exactOffersOf_eq {q} {u} rad{tag} quota{tag} sharedEBank",
        "",
        f"theorem hOe{tag} : OffersOK {q} Oe{tag} :=",
        f"  offersOK_of_receipt {r_ascr}",
        "",
        f"theorem receiptV2_{tag} : Receipt {q} V{tag} (roundOffers Oe{tag}) G{tag} :=",
        f"  receiptExactOf {r_ascr}",
        "",
        f"/-- Generic `Reentry.CellTableCV2 {k_idx} {i_idx}` for Product cell `({q}, {u})`. -/",
        f"def cellTableV2_{tag}Of {{C : Type}} [Fintype C]",
        f"    (ν : Fin {q} → Short2755.Primary.RateAudit.Law C)",
        f"    (Z : Fin {q} → C → ℚ) (hZ : ∀ j c, 0 ≤ Z j c) :",
        f"    Reentry.CellTableCV2 {k_idx} {i_idx} :=",
        f"  cellTableV2Le8OfReceipt {k_idx} {i_idx} (by decide) {r_ascr} ν Z hZ",
        "",
        f"/-- Concrete `Reentry.CellTableCV2 {k_idx} {i_idx}` for Product cell `({q}, {u})`. -/",
        f"def cellTableV2_{tag} : Reentry.CellTableCV2 {k_idx} {i_idx} :=",
        f"  cellTableV2Le8FromReceipt {k_idx} {i_idx} (by decide) {r_ascr}",
        "",
        f"#print axioms roundOffers_Oe{tag}",
        f"#print axioms hOe{tag}",
        f"#print axioms receiptV2_{tag}",
        f"#print axioms cellTableV2_{tag}Of",
        f"#print axioms cellTableV2_{tag}",
        "end",
        f"end {ns}",
        "",
    ]
    return {f"src/Uniform2752FinalPProductCell{tag}V2.lean": "\n".join(lines).encode("utf-8")}


def uses_shared_guard(q, u):
    """The C1 layout covers the selected 33 cells, leaving four width-32 cells in V2."""
    return 9 <= q <= 27 and (u == 16 or (u == 32 and 12 <= q <= 25))


def _guard_module(q):
    # At fixed q the guard is width-independent. Both cells share the width-16 check.
    return f"""import Uniform2752FinalPProductC1cProto
import Uniform2752FinalPProductGBankQ{q}A
import Uniform2752FinalPProductGBankQ{q}B
import Uniform2752FinalPProductCell{q}_16Defs

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.GBankQ{q}Guard

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.GBankQ{q}
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

theorem gBankQ{q}_eq : gBankQ{q} = buildGuardFeeBank {q} :=
  NatBank.eq_build_of_navOK (guardFeeLeaf {q}) 7 5 32 gBankQ{q} rfl (by decide +kernel)
    ⟨gSub_eq_0, gSub_eq_1, gSub_eq_2, gSub_eq_3, gSub_eq_4, gSub_eq_5, gSub_eq_6, gSub_eq_7,
     gSub_eq_8, gSub_eq_9, gSub_eq_10, gSub_eq_11, gSub_eq_12, gSub_eq_13, gSub_eq_14, gSub_eq_15,
     gSub_eq_16, gSub_eq_17, gSub_eq_18, gSub_eq_19, gSub_eq_20, gSub_eq_21, gSub_eq_22, gSub_eq_23,
     gSub_eq_24, gSub_eq_25, gSub_eq_26, gSub_eq_27, gSub_eq_28, gSub_eq_29, gSub_eq_30, gSub_eq_31,
     trivial⟩

private theorem guard_antitone_ok : checkGuardFeeAntitone {q} gBankQ{q} = true := by
  decide +kernel

private abbrev kdLeaf : ℕ → ℕ × ℕ := kdGuardLeaf {q} 9 stateByRank9 gBankQ{q}

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def kdGuardBank : PairBank := eval% buildKDGuardBank {q} 9 stateByRank9 gBankQ{q}

private abbrev kdN (i : ℕ) : PairBank := kdGuardBank.nav 4 i
private abbrev kdE (i : ℕ) : PairBank := PairBank.build kdLeaf 7 i 16

private theorem kdSub_0 : kdN 0 = kdE 0 := by decide +kernel
private theorem kdSub_1 : kdN 1 = kdE 1 := by decide +kernel
private theorem kdSub_2 : kdN 2 = kdE 2 := by decide +kernel
private theorem kdSub_3 : kdN 3 = kdE 3 := by decide +kernel
private theorem kdSub_4 : kdN 4 = kdE 4 := by decide +kernel
private theorem kdSub_5 : kdN 5 = kdE 5 := by decide +kernel
private theorem kdSub_6 : kdN 6 = kdE 6 := by decide +kernel
private theorem kdSub_7 : kdN 7 = kdE 7 := by decide +kernel
private theorem kdSub_8 : kdN 8 = kdE 8 := by decide +kernel
private theorem kdSub_9 : kdN 9 = kdE 9 := by decide +kernel
private theorem kdSub_10 : kdN 10 = kdE 10 := by decide +kernel
private theorem kdSub_11 : kdN 11 = kdE 11 := by decide +kernel
private theorem kdSub_12 : kdN 12 = kdE 12 := by decide +kernel
private theorem kdSub_13 : kdN 13 = kdE 13 := by decide +kernel
private theorem kdSub_14 : kdN 14 = kdE 14 := by decide +kernel
private theorem kdSub_15 : kdN 15 = kdE 15 := by decide +kernel

private theorem kdGuardBank_eq :
    kdGuardBank = buildKDGuardBank {q} 9 stateByRank9 gBankQ{q} :=
  PairBank.eq_build_of_navOK kdLeaf 7 4 16 kdGuardBank rfl (by decide +kernel)
    ⟨kdSub_0, kdSub_1, kdSub_2, kdSub_3, kdSub_4, kdSub_5, kdSub_6, kdSub_7,
     kdSub_8, kdSub_9, kdSub_10, kdSub_11, kdSub_12, kdSub_13, kdSub_14, kdSub_15, trivial⟩

private theorem kdGuard_top76_ok : checkKDGuardTop76 9 kdGuardBank = true := by
  decide +kernel

private abbrev b11Leaf : ℕ → ℕ × ℕ := guardFromKDLeaf {q} 9 stateByRank9 kdGuardBank
private abbrev b11N (i : ℕ) : PairBank := Cell{q}_16.bank11_{q}_16.nav 4 i
private abbrev b11E (i : ℕ) : PairBank := PairBank.build b11Leaf 7 i 16

private theorem b11Sub_0 : b11N 0 = b11E 0 := by decide +kernel
private theorem b11Sub_1 : b11N 1 = b11E 1 := by decide +kernel
private theorem b11Sub_2 : b11N 2 = b11E 2 := by decide +kernel
private theorem b11Sub_3 : b11N 3 = b11E 3 := by decide +kernel
private theorem b11Sub_4 : b11N 4 = b11E 4 := by decide +kernel
private theorem b11Sub_5 : b11N 5 = b11E 5 := by decide +kernel
private theorem b11Sub_6 : b11N 6 = b11E 6 := by decide +kernel
private theorem b11Sub_7 : b11N 7 = b11E 7 := by decide +kernel
private theorem b11Sub_8 : b11N 8 = b11E 8 := by decide +kernel
private theorem b11Sub_9 : b11N 9 = b11E 9 := by decide +kernel
private theorem b11Sub_10 : b11N 10 = b11E 10 := by decide +kernel
private theorem b11Sub_11 : b11N 11 = b11E 11 := by decide +kernel
private theorem b11Sub_12 : b11N 12 = b11E 12 := by decide +kernel
private theorem b11Sub_13 : b11N 13 = b11E 13 := by decide +kernel
private theorem b11Sub_14 : b11N 14 = b11E 14 := by decide +kernel
private theorem b11Sub_15 : b11N 15 = b11E 15 := by decide +kernel

private theorem bank11_eq_kd :
    Cell{q}_16.bank11_{q}_16 = buildGuardBankFromKD {q} 9 stateByRank9 kdGuardBank :=
  PairBank.eq_build_of_navOK b11Leaf 7 4 16 Cell{q}_16.bank11_{q}_16 rfl (by decide +kernel)
    ⟨b11Sub_0, b11Sub_1, b11Sub_2, b11Sub_3, b11Sub_4, b11Sub_5, b11Sub_6, b11Sub_7,
     b11Sub_8, b11Sub_9, b11Sub_10, b11Sub_11, b11Sub_12, b11Sub_13, b11Sub_14, b11Sub_15, trivial⟩

theorem wf_ok_11 :
    checkRange 0 2002 (checkWellFormedAt {q} Cell{q}_16.stateBankCell 11 Cell{q}_16.bank11_{q}_16) = true :=
  (guardBank_wf76_and_ok rfl checkRankInv9_ok guard_antitone_ok
    kdGuardBank_eq kdGuard_top76_ok bank11_eq_kd).1

theorem guard_ok :
    checkRange 0 2002 (checkGuardAt {q} Cell{q}_16.stateBankCell gBankQ{q} Cell{q}_16.bank11_{q}_16) = true :=
  (guardBank_wf76_and_ok rfl checkRankInv9_ok guard_antitone_ok
    kdGuardBank_eq kdGuard_top76_ok bank11_eq_kd).2

end Uniform2754.ChainDetailed.Product.GBankQ{q}Guard
""".encode()


def _nav_ranges(name, bank, depth, expected, start, size, alias):
    head = f"private abbrev N{alias} (i : ℕ) := PairBank.navEqRange {bank} {depth} {expected} i 8 = true"
    checks = [
        f"private theorem {name}_{i} : N{alias} {i} := by decide +kernel"
        for i in range(start, start + size, 8)
    ]
    return "\n".join([head, *checks])


def _nav_join(name, start, stride, n):
    args = " ".join(f"{name}_{start + j * stride}" for j in range(n))
    return f"PairBank.navEqRange_join{n} {start} {stride} {args}"


def _checked_block(q, u, mask, j, depth=6, *, index=0):
    """Check one contract bank followed by a sentinel-free checked step bank."""
    tag = f"{q}_{u}"
    visibility = "" if j == 4 else "private "
    following = f"wf_ok_{j+1}" if j < 10 else f"GBankQ{q}Guard.wf_ok_11"
    if j == 3:
        # The contract ranges are distributed over the four B modules.
        prefix = ""
        joined = _nav_join("cRange_3", 0, 1 << (depth - 2), 4)
    else:
        prefix = f"""private abbrev cLeaf_{j} : ℕ → ℕ × ℕ :=
  contractLeafFast {q} {u} 9 {mask} {j} stateBankCell sharedEBank panelOnes panelMask bank{j+1}_{tag}

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
{visibility}def cBank_{j} : PairBank := eval% PairBank.build cLeaf_{j} 13 0 1

private abbrev cE_{j} (i : ℕ) : PairBank := PairBank.build cLeaf_{j} 7 i 64

"""
        prefix += _nav_ranges(f"cR_{j}", f"cBank_{j}", depth, f"cE_{j}", 0, 64, 2 * index) + "\n\n"
        joined = _nav_join(f"cR_{j}", 0, 8, 8)
    # The width-32 C1 module reuses the contract bank and has no local contract checks.
    step_alias = 0 if u == 32 and j == 4 else 2 * index + 1
    step_ranges = _nav_ranges(f"sR_{j}", f"bank{j}_{tag}", 5, f"sE_{j}", 0, 32, step_alias)
    return prefix + f"""{visibility}theorem cBank_{j}_eq :
    cBank_{j} = buildContractBank {q} {u} 9 {mask} {j} stateBankCell sharedEBank
      panelOnes panelMask bank{j+1}_{tag} :=
  (PairBank.eq_build_of_navEqRange cLeaf_{j} {13-depth if j != 3 else 15-depth} {depth} {1 << depth} cBank_{j} rfl (by decide +kernel)
    ({joined})).trans
    (buildContractBankFast_eq {q} {u} 9 {mask} {j} stateBankCell sharedEBank
      panelOnes panelMask bank{j+1}_{tag})

{visibility}theorem cMeta_ok_{j} :
    checkRange 0 6006 (checkContractMeta {q} {u} 9 {j} stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank{j}_noSentinel10 : bank{j}_{tag}.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_{j} : ℕ → ℕ × ℕ :=
  checkedStepLeaf {q} {u} 9 {mask} rad{tag} quota{tag} stateBankCell {j} cBank_{j}

private abbrev sE_{j} (i : ℕ) : PairBank := PairBank.build sLeaf_{j} 6 i 32

{step_ranges}

private theorem bank{j}_eq_checked :
    bank{j}_{tag} = PairBank.build sLeaf_{j} (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navEqRange sLeaf_{j} 6 5 32 bank{j}_{tag} rfl (by decide +kernel)
    (PairBank.navEqRange_join4 0 8 sR_{j}_0 sR_{j}_8 sR_{j}_16 sR_{j}_24)

private def pW{index} := (checkedStepBank_wf_and_step (by decide : {j} < 11) rfl checkRankInv9_ok
    {following} cBank_{j}_eq cMeta_ok_{j} bank{j}_noSentinel10 bank{j}_eq_checked)
theorem wf_ok_{j} :
    checkRange 0 2002 (checkWellFormedAt {q} stateBankCell {j} bank{j}_{tag}) = true :=
  pW{index}.1

theorem step_block_{j} :
    checkRange 0 2002 (checkStepAt {q} {u} 9 rad{tag} quota{tag}
      stateBankCell sharedEBank panelOnes panelMask {j} bank{j}_{tag} bank{j+1}_{tag}) = true :=
  pW{index}.2

"""


def _shared_cell(modules, q, u, mask):
    """Use computed radii, a shared guard, and compact C1c range proofs."""
    tag = f"{q}_{u}"
    root = "src/Uniform2752FinalPProduct"
    stem = root + "Cell" + tag
    defs = modules[stem + "Defs.lean"].decode()
    defs = defs.replace("Defs\n\n/-!", "Defs\nimport Uniform2752FinalPProductScalarCMat\n\n/-!", 1)
    start = defs.index("/-- 244-bit scalar escape radii")
    end = defs.index(f"def rad{tag} (j k m", start)
    defs = defs[:start] + f"""set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def valTBank{tag} : NatBank := eval% buildValTBank fullLow {q} {u}

def valT_{tag} (b k' : ℕ) : ℕ :=
  if b ≤ 11 ∧ k' ≤ {q} then valTBank{tag}.get (b * 32 + k') else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radBank{tag} : NatBank := eval% buildRadBankFromValT fullLow valTBank{tag} {q} {u}

""" + defs[end:]
    data = modules[stem + "Data.lean"].decode()
    data = data.replace(f"Cell{tag}StepG", f"GBankQ{q}Guard")
    data = data.replace("open Short2755.Primary.RootGame\n",
                        f"open Uniform2754.ChainDetailed.Product.GBankQ{q}\nopen Short2755.Primary.RootGame\n")
    start = data.index("theorem step_ok_all")
    data = data[:start] + f"""abbrev gBankQ{q}_eq : gBankQ{q} = buildGuardFeeBank {q} := GBankQ{q}Guard.gBankQ{q}_eq

abbrev guard_ok : checkRange 0 2002 (checkGuardAt {q} stateBankCell gBankQ{q} bank11_{tag}) = true :=
  GBankQ{q}Guard.guard_ok

theorem wf_ok_all (j : ℕ) (hj : j ≤ 11) :
    checkRange 0 2002 (checkWellFormedAt {q} stateBankCell j (bankAt{tag} j)) = true := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · exact wf_ok_0
  · exact wf_ok_1
  · exact wf_ok_2
  · exact wf_ok_3
  · exact wf_ok_4
  · exact wf_ok_5
  · exact wf_ok_6
  · exact wf_ok_7
  · exact wf_ok_8
  · exact wf_ok_9
  · exact wf_ok_10
  · exact GBankQ{q}Guard.wf_ok_11
  · omega

""" + data[start:]
    if u == 32:
        shared = f"{q}_16"
        defs = defs.replace("import Uniform2752FinalPProductScalarCMat",
                            f"import Uniform2752FinalPProductCell{shared}Defs\nimport Uniform2752FinalPProductScalarCMat")
        start = defs.index(f"def radBank{tag}")
        end = defs.index(f"def quota{tag}", start)
        defs = defs[:start] + f"""def radBank{tag}_low : NatBank := eval% buildRadBankLowFromValT fullLow valTBank{tag} {q} 32

def rad{tag} (j k m : ℕ) : ℕ :=
  if 4 ≤ j then Cell{shared}.rad{shared} j k m
  else if k ≤ 8 ∧ m < 32 then radBank{tag}_low.get ((j * 9 + k) * 32 + m) else 0

""" + defs[end:]
        start = defs.rindex("set_option maxHeartbeats", 0, defs.index(f"def bank11_{tag}"))
        end = defs.rindex("set_option maxHeartbeats", 0, defs.index(f"def bank4_{tag}"))
        defs = defs[:start] + "".join(
            f"abbrev bank{b}_{tag} : PairBank := Cell{shared}.bank{b}_{shared}\n"
            for b in range(11, 4, -1)
        ) + defs[end:]
        for step in ("C", "D1", "D", "E1", "E", "F"):
            data = data.replace(f"Cell{tag}Step{step}\n", f"Cell{shared}Step{step}\n")
        data = data.replace("import Uniform2752FinalPProductEBank\n",
                            "import Uniform2752FinalPProductC1cProto\nimport Uniform2752FinalPProductEBank\n")
        for j in range(5, 11):
            data = data.replace(f"exact wf_ok_{j}\n", f"exact Cell{shared}.wf_ok_{j}\n")
        equalities = "".join(
            f"private theorem rad{j}_eq : checkRadEqAtBlock {q} Cell{shared}.rad{shared} rad{tag} {j} = true := by decide +kernel\n"
            for j in range(5, 11)
        )
        transfers = "".join(f"""private theorem step_block_{j} :
    checkRange 0 2002 (checkStepAt {q} 32 9 rad{tag} quota{tag}
      stateBankCell sharedEBank panelOnes panelMask {j} bank{j}_{tag} bank{j+1}_{tag}) = true :=
  checkStepAt_congr_rad_quota (by decide : 5 ≤ {j}) rad{j}_eq rfl rfl Cell{shared}.step_block_{j}
""" for j in range(5, 11))
        data = data.replace("theorem step_ok_all", equalities + "\n" + transfers + "\ntheorem step_ok_all")
    result = {stem + "Defs.lean": defs.encode(), stem + "Data.lean": data.encode()}
    header = f"""set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell{tag}

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

"""
    footer = f"end Uniform2754.ChainDetailed.Product.Cell{tag}\n"
    steps = [("A", [2, 1, 0], "B2"), ("C1", [4], "C"), ("C", [5], "D1"),
             ("D1", [6], "D"), ("D", [7], "E1"), ("E1", [8], "E"), ("E", [9], "F"), ("F", [10], None)]
    if u == 32:
        # Only the first four steps require new contract banks.
        steps = steps[:1]
        text = (f"import Uniform2752FinalPProductCell{tag}Defs\n"
                f"import Uniform2752FinalPProductCell{shared}StepC1\n"
                "import Uniform2752FinalPProductC1cProto\n\n" + header)
        text += f"""private theorem cBank_4_eq :
    Cell{shared}.cBank_4 = buildContractBank {q} 32 9 15 4 stateBankCell sharedEBank
      panelOnes panelMask bank5_{tag} :=
  Cell{shared}.cBank_4_eq.trans
    (buildContractBank_congr_j4 {q} 9 15 15 stateBankCell sharedEBank
      panelOnes panelMask Cell{shared}.bank5_{shared})

private theorem cMeta_ok_4 :
    checkRange 0 6006 (checkContractMeta {q} 32 9 4 stateBankCell sharedEBank) = true := by
  rw [← checkContractMeta_congr_j4 {q} 9 stateBankCell sharedEBank]
  exact Cell{shared}.cMeta_ok_4

"""
        block = _checked_block(q, u, mask, 4)
        block = block[block.index("private theorem bank4_noSentinel10"):]
        text += block.replace("stateBankCell 4 cBank_4", f"stateBankCell 4 Cell{shared}.cBank_4").replace(
            "wf_ok_5 ", f"Cell{shared}.wf_ok_5 ")
        text += "#print axioms wf_ok_4\n#print axioms step_block_4\n"
        result[stem + "StepC1.lean"] = (text + footer).encode()

    for suffix, js, parent in steps:
        dep = f"Cell{tag}Step{parent}" if parent else f"GBankQ{q}Guard"
        text = (f"import Uniform2752FinalPProductCell{tag}Defs\n"
                f"import Uniform2752FinalPProduct{dep}\n"
                "import Uniform2752FinalPProductC1cProto\n\n" + header)
        text += "".join(_checked_block(q, u, mask, j, index=i) for i, j in enumerate(js))
        if suffix == "C1":
            text += f"#print axioms cBank_{js[0]}_eq\n#print axioms cMeta_ok_{js[0]}\n"
        for name in ["wf_ok", "step_block"]:
            text += "".join(f"#print axioms {name}_{j}\n" for j in reversed(js))
        result[stem + f"Step{suffix}.lean"] = (text + footer).encode()

    depth = 7 if mask == 7 else 8
    size = 1 << (depth - 2)
    for part, suffix in enumerate(["B1", "B1b", "B2a", "B2"]):
        path = stem + f"Step{suffix}.lean"
        old = modules[path].decode()
        cut = "set_option exponentiation.threshold 100000\n"
        text = old[:old.index(cut) + len(cut)] + "\n"
        start = size * part
        if part == 0:
            text = text.replace("ProductCellCompact", "ProductC1cProto")
            text += f"""/-- Contract leaf function of block `3`. -/
abbrev cLeaf_3 : ℕ → ℕ × ℕ := contractLeafFast {q} {u} 9 {mask} 3 stateBankCell sharedEBank panelOnes panelMask bank4_{tag}
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def cBank_3 : PairBank := eval% PairBank.build cLeaf_3 15 0 1
abbrev cE_3 (i : ℕ) : PairBank := PairBank.build cLeaf_3 {15-depth} i {1 << depth}

"""
        elif part == 3:
            text = text.replace("ProductCellCompact", f"ProductCell{tag}StepC1\nimport Uniform2752FinalPProductC1cProto")
            text += "\n\n"
        else:
            text += "\n"
        text += _nav_ranges("cR_3", "cBank_3", depth, "cE_3", start, size, 0) + "\n"
        private = "private " if part == 3 else ""
        text += (f"{private}theorem cRange_3_{start} : PairBank.navEqRange cBank_3 {depth} cE_3 {start} {size} = true :=\n"
                 f"  {_nav_join('cR_3', start, 8, size // 8)}\n\n")
        if part == 3:
            text += "\n" + _checked_block(q, u, mask, 3, depth)
            text += "#print axioms wf_ok_3\n#print axioms step_block_3\n"
        else:
            text += f"#print axioms cRange_3_{start}\n"
        result[path] = (text + footer).encode()
    return result


def emit_cell_modules_v2(store):
    """Emit a compact cell, applying the shared C1 layout where available."""
    modules = compact_cell.compact_cell_modules(_emit_cell_modules_v2_raw(store))
    q, u = store["q"], store["u"]
    if uses_shared_guard(q, u):
        modules = _shared_cell(modules, q, u, store["shift_mask3"])
    return _cell_sources(modules)


def _emit_cell_modules_v2_raw(store):
    """Emit the 16 Lean modules (<11 GB RAM each) for one q >= 9 Product cell (q, u)."""
    q = store["q"]
    u = store["u"]
    if q < 9:
        raise ValueError(f"emit_cell_modules_v2 requires q >= 9, got ({q}, {u})")
    cap_n = store["cap_n"]
    shift_mask3 = store["shift_mask3"]
    n_states = len(store["all_states"])
    tag = f"{q}_{u}"
    k_idx = 0 if u == 16 else 1
    i_idx = q - 1
    ns = f"Uniform2754.ChainDetailed.Product.Cell{tag}"
    g_ns = f"Uniform2754.ChainDetailed.Product.GBankQ{q}"

    open_note = (
        f"named scalar root hypothesis `hscalar : ScalarRootBound {k_idx} ν Z L{tag}` "
        "for roots `k' = j.val + 1 ≥ 9` (`¬ (j.val < 8)`)"
    )

    # 1. Defs.lean
    defs_lines = [
        "import Uniform2752FinalPProductCellCommonV2",
        "import Uniform2752FinalPProductEBankDefs",
        f"import Uniform2752FinalPProductGBankQ{q}Defs",
        "",
        "/-!",
        "Statement and proofs; built by the lead before landing.",
        "",
        "Generated by `python3 -B -m generators.CandidateProductCells`.",
        "",
        f"Statement first. Per-cell parameters (`radBank{tag}`, `rad{tag}`, `quota{tag}`, `scalar0_{tag}`),",
        f"`eval%` block banks `bank11_{tag}..bank0_{tag}`, and symbolic store",
        f"`(V{tag}, Oe{tag}, O{tag}, G{tag}, L{tag})` for Product cell `(q, u) = ({q}, {u})`",
        f"(`k = {k_idx} : Fin 3`, `i = {i_idx} : Fin 28`).",
        f"Namespace `{ns}`.",
        "Status of pieces:",
        "* definitions only (status (a)): kernel verification of `bank11..bank0` lives in",
        "  `StepA`, `StepB1..B2`, `StepC1..F`, `StepG`, and `Data`",
        "  (each module capped at <= 248k shifts and <= 64-state slices, < 11 GB RAM);",
        f"* open inputs at `Data` (status (c), OPEN): {open_note}.",
        "-/",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        "set_option Elab.async false",
        "open Uniform2754.ChainCompact",
        "open Uniform2754.ChainDetailed.Product.CellCommon",
        "open Uniform2754.ChainDetailed.Product.SharedEBank",
        f"open {g_ns}",
        "open Short2755.Primary.RootGame.Alias29",
        "",
        f"abbrev qCellVal : ℕ := {q}",
        f"abbrev uCellVal : ℕ := {u}",
        f"abbrev capNVal : ℕ := {cap_n}",
        f"abbrev shiftMask3Val : ℕ := {shift_mask3}",
        f"abbrev stateBankCell : NatBank := stateByRank{cap_n}",
        "",
        *_emit_rad_bank_defs(tag, emitted_rad_table(store)),
        "",
        f"def quota{tag} : ℕ → List (ℕ × ℕ × ℕ)",
    ]
    for seen in range(q + 1):
        q_wts = product.quota(q, u, seen)
        q_entries = ", ".join(
            f"({sh},{w.numerator},{w.denominator})" for sh, w in enumerate(q_wts) if w
        )
        defs_lines.append(f"  | {seen} => [{q_entries}]")
    defs_lines.append("  | _ => [(0, 1, 1)]")

    defs_lines += [
        "",
        f"/-- 244-bit root scalar values `values[0][k']` for `k' ≥ 9` at `(q, u) = ({q}, {u})`. -/",
        f"def scalar0_{tag} : ℕ → ℕ",
    ]
    for kp in range(9, q + 1):
        val = store["scalar0"][kp]
        defs_lines.append(f"  | {kp} => 0x{val:x}")
    defs_lines.append("  | _ => 0")

    defs_lines += [
        "",
        "set_option maxHeartbeats 0 in",
        "set_option maxRecDepth 1000000 in",
        f"def bank11_{tag} : PairBank := eval%",
        f"  buildGuardBank {q} {cap_n} stateBankCell gBankQ{q} padLoOnes padHiOnes",
    ]
    for j in range(10, -1, -1):
        defs_lines += [
            "",
            "set_option maxHeartbeats 0 in",
            "set_option maxRecDepth 1000000 in",
            f"def bank{j}_{tag} : PairBank := eval%",
            f"  buildStepBankFast {q} {u} {cap_n} {shift_mask3} rad{tag} quota{tag} stateBankCell sharedEBank",
            f"    panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes {j} bank{j + 1}_{tag}",
        ]

    defs_lines += [
        "",
        f"def bankAt{tag} : ℕ → PairBank",
        f"  | 0 => bank0_{tag} | 1 => bank1_{tag} | 2 => bank2_{tag} | 3 => bank3_{tag}",
        f"  | 4 => bank4_{tag} | 5 => bank5_{tag} | 6 => bank6_{tag} | 7 => bank7_{tag}",
        f"  | 8 => bank8_{tag} | 9 => bank9_{tag} | 10 => bank10_{tag} | _ => bank11_{tag}",
        "",
        "noncomputable section",
        "",
        f"/-- `Page` instance `V{tag}` for Product cell `({q}, {u})`. -/",
        f"def V{tag} : ChainDetailed.Page := pageOf {q} {cap_n} bankAt{tag}",
        "",
        f"/-- Unrounded rational `ExactOffers` instance `Oe{tag}` for Product cell `({q}, {u})`. -/",
        f"def Oe{tag} : ExactOffers := exactOffersOf {q} {u} rad{tag} quota{tag} sharedEBank",
        "",
        f"/-- Rounded `Offers` instance `O{tag}` for Product cell `({q}, {u})`. -/",
        f"def O{tag} : Offers := offersOf {q} {u} rad{tag} quota{tag} sharedEBank",
        "",
        f"/-- Guard table `G{tag}` for Product cell `({q}, {u})`. -/",
        f"def G{tag} : Mix.State → ℕ → ℚ := guardOf {q} gBankQ{q}",
        "",
        f"def L{tag} : Fin {q} → ℕ → ℚ := LRootGe9 (Event.width ({k_idx} : Fin 3)) {q} V{tag} scalar0_{tag}",
        "",
        "end",
        f"end {ns}",
        "",
    ]

    def _emit_step_mod_v2(step_suffix, j_list, include_wf_guard=False):
        imports = [f"import Uniform2752FinalPProductCell{tag}Defs"]
        if include_wf_guard:
            imports += [
                f"import Uniform2752FinalPProductGBankQ{q}A",
                f"import Uniform2752FinalPProductGBankQ{q}B",
            ]
        if j_list:
            desc_extra = " plus `wf_ok_all` and `guard_ok`" if include_wf_guard else ""
            stmt_lines = [
                "Statement first. Contract-memoized `decide +kernel` step verification for blocks",
                f"`j ∈ {{{', '.join(map(str, j_list))}}}`{desc_extra} on Product cell `({q}, {u})`.",
            ]
        else:
            stmt_lines = [
                f"Statement first. Kernel-checked `gBankQ{q}_eq`, `wf_ok_all`, and `guard_ok`",
                f"on Product cell `({q}, {u})`.",
            ]
        s_lines = [
            *imports,
            "",
            "/-!",
            "Statement and proofs; built by the lead before landing.",
            "",
            "Generated by `python3 -B -m generators.CandidateProductCells`.",
            "",
            *stmt_lines,
            f"Namespace `{ns}`.",
            "Status of pieces: all theorems in this module are status (a) kernel checks (no open inputs).",
            "-/",
            "set_option autoImplicit false",
            "",
            f"namespace {ns}",
            "",
            "set_option Elab.async false",
            "open Uniform2754.ChainDetailed.Product.CellCommon",
            "open Uniform2754.ChainDetailed.Product.SharedEBank",
            f"open {g_ns}",
            "set_option maxHeartbeats 20000000",
            "set_option maxRecDepth 64000",
            "set_option exponentiation.threshold 100000",
            "",
        ]
        axiom_targets = []
        for j in j_list:
            full_d, split_d = _contract_split_depth_for_block(store, j)
            sub_d = full_d - split_d
            n_subs = 1 << split_d
            leaf_expr = (
                f"(contractLeaf {q} {u} {cap_n} {shift_mask3} {j} "
                f"stateBankCell sharedEBank panelOnes panelMask bank{j + 1}_{tag})"
            )
            if split_d == 0:
                s_lines += [
                    "set_option maxHeartbeats 0 in",
                    "set_option maxRecDepth 1000000 in",
                    f"private def cBank_{j} : PairBank := eval% PairBank.build {leaf_expr} {full_d} 0 1",
                    "",
                    f"private theorem cBank_{j}_eq : cBank_{j} =",
                    f"    buildContractBank {q} {u} {cap_n} {shift_mask3} {j} stateBankCell sharedEBank",
                    f"      panelOnes panelMask bank{j + 1}_{tag} := by decide +kernel",
                    "",
                ]
            else:
                for b in range(n_subs):
                    s_lines += [
                        "set_option maxHeartbeats 0 in",
                        "set_option maxRecDepth 1000000 in",
                        f"private def cSub_{j}_{b} : PairBank := eval% PairBank.build {leaf_expr} {sub_d} {b} {n_subs}",
                    ]
                c_tree = _emit_bank_tree(
                    lambda b, _s, jj=j: f"cSub_{jj}_{b}", split_d, ctor_str="PairBank.mkBit"
                )
                s_lines += ["", f"private def cBank_{j} : PairBank := {c_tree}", ""]
                for b in range(n_subs):
                    s_lines.append(
                        f"private theorem cSub_eq_{j}_{b} : cSub_{j}_{b} = "
                        f"PairBank.build {leaf_expr} {sub_d} {b} {n_subs} := by decide +kernel"
                    )
                unfold_rhs = _emit_bank_tree(
                    lambda b, st, sd=sub_d: f"(PairBank.build f {sd} {b} {st})",
                    split_d,
                    ctor_str="PairBank.mkBit",
                )
                congr_t = _emit_congr_tree(
                    lambda b, _s, jj=j: f"cSub_eq_{jj}_{b}", "pairBank_mkBit_eq", split_d
                )
                s_lines += [
                    "",
                    f"private theorem cBank_unfold_{j} (f : ℕ → ℕ × ℕ) :",
                    f"    PairBank.build f {full_d} 0 1 = {unfold_rhs} := rfl",
                    "",
                    f"private theorem cBank_{j}_eq : cBank_{j} =",
                    f"    buildContractBank {q} {u} {cap_n} {shift_mask3} {j} stateBankCell sharedEBank",
                    f"      panelOnes panelMask bank{j + 1}_{tag} :=",
                    f"  Eq.trans {congr_t} (cBank_unfold_{j} {leaf_expr}).symm",
                    "",
                ]

            meta_hi = 3 * n_states
            s_lines.append(
                f"private theorem cMeta_ok_{j} : checkRange 0 {meta_hi} "
                f"(checkContractMeta {q} {u} {cap_n} {j} stateBankCell sharedEBank) = true := by decide +kernel"
            )
            f_slices = _step_fast_slices_for_block(store, j)
            f_names = []
            for sl_idx, (lo, hi) in enumerate(f_slices):
                fn = f"step_fast_{j}_{sl_idx}"
                f_names.append(fn)
                s_lines.append(
                    f"private theorem {fn} : checkRange {lo} {hi} "
                    f"(checkStepFast {q} {u} {cap_n} {shift_mask3} rad{tag} quota{tag} "
                    f"stateBankCell panelOnes {j} cBank_{j} bank{j}_{tag}) = true := by decide +kernel"
                )
            s_lines += [
                f"private theorem step_fast_{j} : checkRange 0 {n_states} "
                f"(checkStepFast {q} {u} {cap_n} {shift_mask3} rad{tag} quota{tag} "
                f"stateBankCell panelOnes {j} cBank_{j} bank{j}_{tag}) = true :=",
                f"  {_emit_join_chain(f_names)}",
                "",
                f"theorem step_block_{j} : checkRange 0 {n_states} "
                f"(checkStepAt {q} {u} {cap_n} rad{tag} quota{tag} stateBankCell sharedEBank "
                f"panelOnes panelMask {j} bank{j}_{tag} bank{j + 1}_{tag}) = true :=",
                f"  checkStepFast_to_checkStep {q} {u} {cap_n} {shift_mask3} rad{tag} quota{tag} "
                f"stateBankCell sharedEBank {j} cBank_{j} bank{j}_{tag} bank{j + 1}_{tag} "
                f"checkRankInv{cap_n}_ok cBank_{j}_eq cMeta_ok_{j} step_fast_{j}",
                "",
            ]
            axiom_targets.append(f"step_block_{j}")

        if include_wf_guard:
            g_unfold = _emit_bank_tree(lambda b, s: f"(NatBank.build f 7 {b} {s})", 5)
            g_congr = _emit_congr_tree(lambda b, _s: f"gSub_eq_{b}", "natBank_bit_eq", 5)
            s_lines += [
                "private theorem natBank_unfold5 (f : ℕ → ℕ) :",
                f"    NatBank.build f 12 0 1 = {g_unfold} := rfl",
                "",
                f"theorem gBankQ{q}_eq : gBankQ{q} = buildGuardFeeBank {q} :=",
                f"  Eq.trans {g_congr} (natBank_unfold5 (guardFeeLeaf {q})).symm",
                "",
                *_emit_rad_bank_eq_proof(tag),
            ]
            axiom_targets.append(f"gBankQ{q}_eq")
            axiom_targets.append(f"radBank{tag}_eq")

            wf_step = WF_STATES_PER_SLICE
            for j in range(12):
                wf_names = []
                pos = 0
                sl_i = 0
                while pos < n_states:
                    nxt = min(n_states, pos + wf_step)
                    wn = f"wf_ok_{j}_{sl_i}"
                    wf_names.append(wn)
                    s_lines.append(
                        f"private theorem {wn} : checkRange {pos} {nxt} "
                        f"(checkWellFormedAt {q} stateBankCell {j} bank{j}_{tag}) = true := by decide +kernel"
                    )
                    pos = nxt
                    sl_i += 1
                s_lines += [
                    f"private theorem wf_ok_{j} : checkRange 0 {n_states} "
                    f"(checkWellFormedAt {q} stateBankCell {j} bank{j}_{tag}) = true :=",
                    f"  {_emit_join_chain(wf_names)}",
                ]
            s_lines += [
                "",
                "theorem wf_ok_all (j : ℕ) (hj : j ≤ 11) :",
                f"    checkRange 0 {n_states} (checkWellFormedAt {q} stateBankCell j (bankAt{tag} j)) = true := by",
                "  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j",
                *[f"  · exact wf_ok_{j}" for j in range(12)],
                "  · omega",
                "",
            ]
            axiom_targets.append("wf_ok_all")

            gd_step = GUARD_STATES_PER_SLICE
            gd_names = []
            pos = 0
            sl_i = 0
            while pos < n_states:
                nxt = min(n_states, pos + gd_step)
                gn = f"guard_ok_{sl_i}"
                gd_names.append(gn)
                s_lines.append(
                    f"private theorem {gn} : checkRange {pos} {nxt} "
                    f"(checkGuardAt {q} stateBankCell gBankQ{q} bank11_{tag}) = true := by decide +kernel"
                )
                pos = nxt
                sl_i += 1
            s_lines += [
                "",
                f"theorem guard_ok : checkRange 0 {n_states} "
                f"(checkGuardAt {q} stateBankCell gBankQ{q} bank11_{tag}) = true :=",
                f"  {_emit_join_chain(gd_names)}",
                "",
            ]
            axiom_targets.append("guard_ok")

        for thm in axiom_targets:
            s_lines.append(f"#print axioms {thm}")
        s_lines += [f"end {ns}", ""]
        return f"src/Uniform2752FinalPProductCell{tag}{step_suffix}.lean", "\n".join(s_lines).encode("utf-8")

    def _emit_multipart_block_mods(j, part_suffixes):
        """Split one block j's cSub sub-banks evenly across len(part_suffixes) chained modules."""
        full_dj, split_dj = _contract_split_depth_for_block(store, j)
        n_parts = len(part_suffixes)
        n_subsj = 1 << split_dj
        if n_subsj % n_parts != 0:
            raise ValueError(f"n_subs={n_subsj} not divisible by {n_parts} at q={q}, u={u}, j={j}")
        sub_dj = full_dj - split_dj
        chunk = n_subsj // n_parts
        leaf_exprj = (
            f"(contractLeaf {q} {u} {cap_n} {shift_mask3} {j} "
            f"stateBankCell sharedEBank panelOnes panelMask bank{j + 1}_{tag})"
        )
        out_mods = {}
        for p_idx, suf in enumerate(part_suffixes):
            lo_b = p_idx * chunk
            hi_b = lo_b + chunk
            is_last = p_idx + 1 == n_parts
            prev_imp = (
                f"import Uniform2752FinalPProductCell{tag}Defs"
                if p_idx == 0
                else f"import Uniform2752FinalPProductCell{tag}{part_suffixes[p_idx - 1]}"
            )
            priv = "private " if is_last else ""
            extra_doc = f", `cBank_{j}_eq`, and `step_block_{j}`" if is_last else ""
            p_lines = [
                prev_imp,
                "",
                "/-!",
                "Statement and proofs; built by the lead before landing.",
                "",
                "Generated by `python3 -B -m generators.CandidateProductCells`.",
                "",
                f"Statement first. Slice `{lo_b}..{hi_b - 1}` of `{n_subsj}` for block `j = {j}` contract",
                f"sub-banks{extra_doc} on Product cell `({q}, {u})`.",
                f"Namespace `{ns}`.",
                "Status of pieces: all declarations in this module are status (a) kernel checks (no open inputs).",
                "-/",
                "set_option autoImplicit false",
                "",
                f"namespace {ns}",
                "",
                "set_option Elab.async false",
                "open Uniform2754.ChainDetailed.Product.CellCommon",
                "open Uniform2754.ChainDetailed.Product.SharedEBank",
                "set_option maxHeartbeats 20000000",
                "set_option maxRecDepth 64000",
                "set_option exponentiation.threshold 100000",
                "",
            ]
            for b in range(lo_b, hi_b):
                p_lines += [
                    "set_option maxHeartbeats 0 in",
                    "set_option maxRecDepth 1000000 in",
                    f"{priv}def cSub_{j}_{b} : PairBank := eval% PairBank.build {leaf_exprj} {sub_dj} {b} {n_subsj}",
                ]
            if not is_last:
                p_lines.append("")
                for b in range(lo_b, hi_b):
                    p_lines.append(
                        f"theorem cSub_eq_{j}_{b} : cSub_{j}_{b} = "
                        f"PairBank.build {leaf_exprj} {sub_dj} {b} {n_subsj} := by decide +kernel"
                    )
                p_lines += [
                    "",
                    f"#print axioms cSub_eq_{j}_{hi_b - 1}",
                    f"end {ns}",
                    "",
                ]
            else:
                c_treej = _emit_bank_tree(
                    lambda b, _s, jj=j: f"cSub_{jj}_{b}", split_dj, ctor_str="PairBank.mkBit"
                )
                p_lines += ["", f"private def cBank_{j} : PairBank := {c_treej}", ""]
                for b in range(lo_b, hi_b):
                    p_lines.append(
                        f"private theorem cSub_eq_{j}_{b} : cSub_{j}_{b} = "
                        f"PairBank.build {leaf_exprj} {sub_dj} {b} {n_subsj} := by decide +kernel"
                    )
                unfold_rhsj = _emit_bank_tree(
                    lambda b, st, sd=sub_dj: f"(PairBank.build f {sd} {b} {st})",
                    split_dj,
                    ctor_str="PairBank.mkBit",
                )
                congr_tj = _emit_congr_tree(
                    lambda b, _s, jj=j: f"cSub_eq_{jj}_{b}", "pairBank_mkBit_eq", split_dj
                )
                meta_hij = 3 * n_states
                p_lines += [
                    "",
                    f"private theorem cBank_unfold_{j} (f : ℕ → ℕ × ℕ) :",
                    f"    PairBank.build f {full_dj} 0 1 = {unfold_rhsj} := rfl",
                    "",
                    f"private theorem cBank_{j}_eq : cBank_{j} =",
                    f"    buildContractBank {q} {u} {cap_n} {shift_mask3} {j} stateBankCell sharedEBank",
                    f"      panelOnes panelMask bank{j + 1}_{tag} :=",
                    f"  Eq.trans {congr_tj} (cBank_unfold_{j} {leaf_exprj}).symm",
                    "",
                    f"private theorem cMeta_ok_{j} : checkRange 0 {meta_hij} "
                    f"(checkContractMeta {q} {u} {cap_n} {j} stateBankCell sharedEBank) = true := by decide +kernel",
                ]
                f_slicesj = _step_fast_slices_for_block(store, j)
                f_namesj = []
                for sl_idx, (lo, hi) in enumerate(f_slicesj):
                    fn = f"step_fast_{j}_{sl_idx}"
                    f_namesj.append(fn)
                    p_lines.append(
                        f"private theorem {fn} : checkRange {lo} {hi} "
                        f"(checkStepFast {q} {u} {cap_n} {shift_mask3} rad{tag} quota{tag} "
                        f"stateBankCell panelOnes {j} cBank_{j} bank{j}_{tag}) = true := by decide +kernel"
                    )
                p_lines += [
                    f"private theorem step_fast_{j} : checkRange 0 {n_states} "
                    f"(checkStepFast {q} {u} {cap_n} {shift_mask3} rad{tag} quota{tag} "
                    f"stateBankCell panelOnes {j} cBank_{j} bank{j}_{tag}) = true :=",
                    f"  {_emit_join_chain(f_namesj)}",
                    "",
                    f"theorem step_block_{j} : checkRange 0 {n_states} "
                    f"(checkStepAt {q} {u} {cap_n} rad{tag} quota{tag} stateBankCell sharedEBank "
                    f"panelOnes panelMask {j} bank{j}_{tag} bank{j + 1}_{tag}) = true :=",
                    f"  checkStepFast_to_checkStep {q} {u} {cap_n} {shift_mask3} rad{tag} quota{tag} "
                    f"stateBankCell sharedEBank {j} cBank_{j} bank{j}_{tag} bank{j + 1}_{tag} "
                    f"checkRankInv{cap_n}_ok cBank_{j}_eq cMeta_ok_{j} step_fast_{j}",
                    "",
                    f"#print axioms step_block_{j}",
                    f"end {ns}",
                    "",
                ]
            out_mods[f"src/Uniform2752FinalPProductCell{tag}{suf}.lean"] = "\n".join(p_lines).encode("utf-8")
        return out_mods

    rel_a, bytes_a = _emit_step_mod_v2("StepA", (0, 1, 2), include_wf_guard=False)
    mods_b3 = _emit_multipart_block_mods(3, ("StepB1", "StepB1b", "StepB2a", "StepB2"))
    rel_c1, bytes_c1 = _emit_step_mod_v2("StepC1", (4,), include_wf_guard=False)
    rel_c, bytes_c = _emit_step_mod_v2("StepC", (5,), include_wf_guard=False)
    rel_d1, bytes_d1 = _emit_step_mod_v2("StepD1", (6,), include_wf_guard=False)
    rel_d, bytes_d = _emit_step_mod_v2("StepD", (7,), include_wf_guard=False)
    rel_e1, bytes_e1 = _emit_step_mod_v2("StepE1", (8,), include_wf_guard=False)
    rel_e, bytes_e = _emit_step_mod_v2("StepE", (9,), include_wf_guard=False)
    mods_f10 = _emit_multipart_block_mods(10, ("StepF1", "StepF"))
    rel_g, bytes_g = _emit_step_mod_v2("StepG", (), include_wf_guard=True)

    data_lines = [
        f"import Uniform2752FinalPProductCell{tag}Defs",
        f"import Uniform2752FinalPProductCell{tag}StepA",
        f"import Uniform2752FinalPProductCell{tag}StepB2",
        f"import Uniform2752FinalPProductCell{tag}StepC1",
        f"import Uniform2752FinalPProductCell{tag}StepC",
        f"import Uniform2752FinalPProductCell{tag}StepD1",
        f"import Uniform2752FinalPProductCell{tag}StepD",
        f"import Uniform2752FinalPProductCell{tag}StepE1",
        f"import Uniform2752FinalPProductCell{tag}StepE",
        f"import Uniform2752FinalPProductCell{tag}StepF",
        f"import Uniform2752FinalPProductCell{tag}StepG",
        "import Uniform2752FinalPProductEBank",
        "",
        "/-!",
        "Statement and proofs; built by the lead before landing.",
        "",
        "Generated by `python3 -B -m generators.CandidateProductCells`.",
        "",
        f"Statement first. Assembly of `step_ok_all`, `roundOffers_Oe{tag} : roundOffers Oe{tag} = O{tag}`,",
        f"`hOe{tag} : OffersOK {q} Oe{tag}`, `receipt{tag} : Product.Receipt {q} V{tag} (roundOffers Oe{tag}) G{tag}`,",
        f"and `Reentry.CellTableCV2 {k_idx} {i_idx}` instances `cellTableV2_{tag}Of` / `cellTableV2_{tag}`",
        f"(plus `cellTable{tag} := (cellTableV2_{tag} hscalar).toC`) for Product cell `(q, u) = ({q}, {u})`",
        f"(`k = {k_idx}`, `i = {i_idx}`).",
        f"Namespace `{ns}`.",
        "Status of pieces:",
        f"* checked data and proved properties (status (a)): `step_ok_all`, `roundOffers_Oe{tag}`,",
        f"  `hOe{tag}`, `receipt{tag}`, `cellTableV2_{tag}Of`, `cellTableV2_{tag}`, `cellTable{tag}`;",
        f"* open inputs (status (c), OPEN): {open_note},",
        "  plus `hfeeAt`, `M`, `rootCost` at `CellTableCV2.bounds`.",
        "-/",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        "set_option Elab.async false",
        "open Uniform2754.ChainDetailed.Product.CellCommon",
        "open Uniform2754.ChainDetailed.Product.SharedEBank",
        "open Short2755.Primary.RootGame",
        "open Short2755.Primary.RootGame.Alias29",
        "",
        "theorem step_ok_all (j : ℕ) (hj : j < 11) :",
        f"    checkRange 0 {n_states} (checkStepAt {q} {u} {cap_n} rad{tag} quota{tag}",
        f"      stateBankCell sharedEBank panelOnes panelMask j (bankAt{tag} j) (bankAt{tag} (j + 1))) = true := by",
        "  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j",
        *[f"  · exact step_block_{j}" for j in range(11)],
        "  · omega",
        "",
        "noncomputable section",
        "",
        f"theorem roundOffers_Oe{tag} : roundOffers Oe{tag} = O{tag} :=",
        f"  roundOffers_exactOffersOf_eq {q} {u} rad{tag} quota{tag} sharedEBank",
        "",
        f"theorem receipt0_{tag} : Receipt {q} V{tag} O{tag} G{tag} :=",
        f"  receiptOfCellChecks rfl checkRankInv{cap_n}_ok wf_ok_all step_ok_all guard_ok",
        f"private abbrev r0 := receipt0_{tag}",
        "",
        f"theorem hOe{tag} : OffersOK {q} Oe{tag} :=",
        f"  offersOK_of_receipt r0",
        "",
        f"/-- Complete exact-pinned `Receipt` instance for Product cell `(q, u) = ({q}, {u})`. -/",
        f"theorem receipt{tag} : Receipt {q} V{tag} (roundOffers Oe{tag}) G{tag} :=",
        f"  receiptExactOf r0",
        "",
        f"/-- Generic `Reentry.CellTableCV2 {k_idx} {i_idx}` for Product cell `({q}, {u})`,",
        "    parameterized by `(C, ν, Z, hZ)` and the status-(c) OPEN scalar root bound",
        f"    `hscalar : ScalarRootBound {k_idx} ν Z L{tag}` on roots `k' = j.val + 1 ≥ 9`. -/",
        f"def cellTableV2_{tag}Of {{C : Type}} [Fintype C]",
        f"    (ν : Fin {q} → Short2755.Primary.RateAudit.Law C)",
        f"    (Z : Fin {q} → C → ℚ) (hZ : ∀ j c, 0 ≤ Z j c)",
        f"    (hscalar : ScalarRootBound {k_idx} ν Z L{tag}) :",
        f"    Reentry.CellTableCV2 {k_idx} {i_idx} :=",
        f"  cellTableV2Ge9OfReceipt {k_idx} {i_idx} scalar0_{tag} r0 ν Z hZ hscalar",
        "",
        f"/-- Concrete `Reentry.CellTableCV2 {k_idx} {i_idx}` for Product cell `({q}, {u})`,",
        f"    taking status-(c) OPEN `hscalar : ScalarRootBound {k_idx} (νCell {k_idx}) (ZCell {k_idx}) L{tag}`. -/",
        f"def cellTableV2_{tag}",
        f"    (hscalar : ScalarRootBound {k_idx} (νCell {k_idx}) (ZCell {k_idx}) L{tag}) :",
        f"    Reentry.CellTableCV2 {k_idx} {i_idx} :=",
        f"  cellTableV2Ge9FromReceipt {k_idx} {i_idx} scalar0_{tag} r0 hscalar",
        "",
        f"/-- Projected `Reentry.CellTableC {k_idx} {i_idx}` with `Cst := CstPhysV2 {k_idx} {q} Oe{tag}`. -/",
        f"def cellTable{tag}",
        f"    (hscalar : ScalarRootBound {k_idx} (νCell {k_idx}) (ZCell {k_idx}) L{tag}) :",
        f"    Reentry.CellTableC {k_idx} {i_idx} :=",
        f"  (cellTableV2_{tag} hscalar).toC",
        "",
        "#print axioms step_ok_all",
        f"#print axioms roundOffers_Oe{tag}",
        f"#print axioms hOe{tag}",
        f"#print axioms receipt{tag}",
        f"#print axioms cellTableV2_{tag}Of",
        f"#print axioms cellTableV2_{tag}",
        f"#print axioms cellTable{tag}",
        "end",
        f"end {ns}",
        "",
    ]

    out = {
        f"src/Uniform2752FinalPProductCell{tag}Defs.lean": "\n".join(defs_lines).encode("utf-8"),
        rel_a: bytes_a,
        **mods_b3,
        rel_c1: bytes_c1,
        rel_c: bytes_c,
        rel_d1: bytes_d1,
        rel_d: bytes_d,
        rel_e1: bytes_e1,
        rel_e: bytes_e,
        **mods_f10,
        rel_g: bytes_g,
        f"src/Uniform2752FinalPProductCell{tag}Data.lean": "\n".join(data_lines).encode("utf-8"),
    }
    return out


def emit_bundle(
    shared=False,
    shared_v2=False,
    v2_upgrades=(),
    gbanks=(),
    cells=(),
    v2_cells=False,
    verify=True,
):
    """Emit the requested bundle of shared, GBank, V2-upgrade, and per-cell Lean modules."""
    _, edge_groups = build_shared_shape_tables()
    modules = {}
    if shared:
        modules.update(emit_common_module())
        modules.update(emit_shared_ebank_modules(edge_groups))
    if shared_v2:
        modules.update(emit_common_v2_module())
    for q, u in v2_upgrades:
        modules.update(emit_v2_upgrade_module(q, u))
    for q in gbanks:
        modules.update(emit_gbank_modules_for_q(q))
        if uses_shared_guard(q, 16):
            modules[f"src/Uniform2752FinalPProductGBankQ{q}Guard.lean"] = _guard_module(q)
    for q, u in cells:
        use_v2 = bool(v2_cells or q >= 9)
        if verify:
            modules.update(emit_cell_modules_cached(q, u, use_v2, True))
        else:
            # Reuse verified cached output if already computed in this process.
            modules.update(emit_cell_modules_cached(q, u, use_v2, False))
    return modules


def emit_active_batches_bundle(batches=ACTIVE_BATCHES, verify_latest_only=True):
    """Emit cumulative module dictionary across all active/landed batches (<90 MB RAM)."""
    modules = {}
    last_idx = len(batches) - 1
    for idx, bname in enumerate(batches):
        spec = BATCH_SPECS[bname]
        verify_batch = (not verify_latest_only) or (idx == last_idx)
        modules.update(
            emit_bundle(
                shared=spec["shared"],
                shared_v2=spec["shared_v2"],
                v2_upgrades=spec["v2_upgrades"],
                gbanks=spec["gbanks"],
                cells=spec["cells"],
                v2_cells=spec["v2_cells"],
                verify=verify_batch,
            )
        )
    return modules


def format_sha256_manifest(root, modules):
    """Format deterministic SHA-256 manifest including emitted Lean modules, generator, and test."""
    entries = dict(modules)
    for extra_rel in (
        "generators/CandidateProductCells.py",
        "tools/test_candidate_product_cells.py",
    ):
        extra_path = root / extra_rel
        if extra_path.is_file():
            entries[extra_rel] = extra_path.read_bytes()
    lines = [
        f"{sha256(entries[rel]).hexdigest()}  {rel}\n"
        for rel in sorted(entries.keys())
    ]
    return "".join(lines).encode("utf-8")


def _parse_cell_arg(token):
    parts = token.split("_")
    if len(parts) != 2:
        raise ValueError(f"expected Q_U cell token, got {token}")
    return int(parts[0]), int(parts[1])


def main():
    all_presets = {**BATCH_SPECS, **REFRESH_SPECS}
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--root", type=Path, default=Path("."), help="target root directory")
    parser.add_argument("--batch", choices=sorted(all_presets.keys()), help="named batch preset")
    parser.add_argument("--shared", action="store_true", help="emit Common + shared 40-cell EBank")
    parser.add_argument("--shared-v2", action="store_true", help="emit CommonV2 ExactOffers bridge")
    parser.add_argument("--v2-upgrades", nargs="*", default=(), help="q<=8 cells Q_U for V2 wrapper")
    parser.add_argument("--gbanks", nargs="*", type=int, default=(), help="loads q for GBankQ{q}")
    parser.add_argument("--cells", nargs="*", default=(), help="cells Q_U to emit (e.g. 9_16 9_32)")
    parser.add_argument("--v2-cells", action="store_true", help="emit CellTableCV2 layout")
    parser.add_argument("--check", action="store_true", help="verify committed files and manifest")
    args = parser.parse_args()

    try:
        explicit = bool(
            args.batch
            or args.shared
            or args.shared_v2
            or args.v2_upgrades
            or args.gbanks
            or args.cells
        )
        if not explicit:
            modules = emit_active_batches_bundle()
            manifest_modules = modules
        else:
            shared = args.shared
            shared_v2 = args.shared_v2
            v2_upgrades = [_parse_cell_arg(tok) for tok in args.v2_upgrades]
            gbanks = list(args.gbanks)
            cells = [_parse_cell_arg(tok) for tok in args.cells]
            v2_cells = args.v2_cells
            if args.batch:
                spec = all_presets[args.batch]
                shared = shared or spec["shared"]
                shared_v2 = shared_v2 or spec["shared_v2"]
                v2_cells = v2_cells or spec["v2_cells"]
                for cu in spec["v2_upgrades"]:
                    if cu not in v2_upgrades:
                        v2_upgrades.append(cu)
                for q in spec["gbanks"]:
                    if q not in gbanks:
                        gbanks.append(q)
                for c in spec["cells"]:
                    if c not in cells:
                        cells.append(c)
            modules = emit_bundle(
                shared=shared,
                shared_v2=shared_v2,
                v2_upgrades=tuple(v2_upgrades),
                gbanks=tuple(gbanks),
                cells=tuple(cells),
                v2_cells=v2_cells,
            )
            if args.batch in ACTIVE_BATCHES or args.batch in REFRESH_SPECS:
                manifest_modules = emit_active_batches_bundle()
            else:
                manifest_modules = modules

        manifest = format_sha256_manifest(args.root, manifest_modules)
    except (OSError, OverflowError, ValueError) as exc:
        parser.error(str(exc))

    manifest_path = args.root / "data" / "CandidateProductCells.sha256"
    if args.check:
        for rel, content in modules.items():
            path = args.root / rel
            if not path.is_file() or path.read_bytes() != content:
                raise SystemExit(f"mismatch in {path}")
        if not manifest_path.is_file() or manifest_path.read_bytes() != manifest:
            raise SystemExit(f"mismatch in {manifest_path}")
        return

    for rel, content in modules.items():
        path = args.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)
    manifest_path.parent.mkdir(parents=True, exist_ok=True)
    manifest_path.write_bytes(manifest)


if __name__ == "__main__":
    main()
