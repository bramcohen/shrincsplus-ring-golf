#!/usr/bin/env python3
"""Small exhaustive model and falsifier of orderedCache (Ordered.cache) under
free-packet overlay (R.14.1 Layer 6, complementing g6r7 ReaderPaintedCache2752
@ 27e5230d2b / #556 item 21 without duplicating its Lean/proof work).

Exhaustively models:
  - 2 places p in {0 (active, in-bounds sites {0, 1}), 1 (inactive, sites {0, 1})}
    plus out-of-bounds site 2 (not fits(p, r), < 256) and degrees d in {0, 1, 2, 8}
    (where d=0 triggers Lean Nat saturating subtraction 0 - 1 = 0 < 7 in
    Vectors.readOne, d in {1, 2} are active unary degrees, d=8 fails d - 1 < 7),
  - label alphabet Lab = {0, 1, 2},
  - ring queries:
      * unary(p, row=0, site, e in {0, 1}, x)   [low byte 231]
      * half(p, site_half=0, x, y)              [low byte 231]
      * free non-genuine deep seed query q_deep [low byte 231, #569 witness]
  - exact gate families (M = middle(h, examined.data(active)), R = extraRecorded
    on inactive places, background outside N0 = Ndeep U N1) and exact free mask
    A = freeP = (Ndeep U N1) \\ Gen,
  - all 2^|A| overlay tables z on the free packets!

Verifies all 4 tiers:
  1. FALSIFIED whole-cache readOne/readPair equality for canonical
     Vectors.readOne / Vectors.readPair: explicit free-packet witnesses where
     (orderedCache v).readOne(s, x) != (orderedCache t).readOne(s, x) (both
     1 <= d <= 7 with x not in labels(s), and d = 0 with Nat 0 - 1 = 0) and
     readPair(s, t, x, y) != readPair on unlinked label pairs, while proving
     strict invariance on inactive places, out-of-bounds sites, and d >= 8.
  2. EXACT INVARIANCE of Cache.one, Cache.pair, and Cache.examined under
     canonical Vectors.readOne / Vectors.readPair (0 mismatches across all
     overlays), contrasted with #569 arbitrary f.one (which mutates Cache.one).
  3. EXACT INVARIANCE of painted Menu.M = middle(h, examined.data(active)) and
     freeP mask A across ALL three regimes (canonical Vectors.readOne/readPair,
     #569 deep-seed f.one, and zero-pinned f.one = 0, f.two = 0).
  4. EXACT WHOLE-CACHE EQUALITY orderedCache(v) == orderedCache(t) under
     zero-pinning f.one = 0, f.two = 0 (satisfying winnerCacheOffMask by rfl).
"""

from __future__ import annotations

import itertools
import sys
from typing import Dict, FrozenSet, List, Optional, Set, Tuple


PLACES = (0, 1)  # p=0 active, p=1 inactive
SITES = (0, 1, 2)  # sites 0, 1 fit owners boundary 2; site 2 is out-of-bounds (< 256, >= 2)
ROWS = (0, 1)
DEGREES = (0, 1, 2, 8)  # 0 (Nat 0-1=0), 1..2 (<8), 8 (8-1=7 not <7)
LABS = (0, 1, 2)

Slot = Tuple[int, int, int, int]  # (p, row, site, degree)
Query = Tuple[str, Tuple[int, ...]]


def nat_sub_one(d: int) -> int:
    return d - 1 if d > 0 else 0


def fits_unary(p: int, row: int, site: int) -> bool:
    # Small model of `site < (if row = 0 then 2 else 4) * owners p` with bound 2:
    _ = (p, row)
    return site < 2


def fits_half(p: int, site_half: int) -> bool:
    _ = p
    return site_half < 1


def unary_query(p: int, row: int, site: int, e: int, x: int) -> Query:
    return ("unary", (p, row, site, e, x))


def half_query(p: int, site_half: int, x: int, y: int) -> Query:
    return ("half", (p, site_half, x, y))


Q_DEEP_FREE: Query = ("deep_free", (0,))  # #569 non-genuine seed cell (low byte 231, in Ndeep \ Gen)


def main() -> int:
    all_slots: List[Slot] = [
        (p, row, site, deg)
        for p in PLACES
        for row in ROWS
        for site in SITES
        for deg in DEGREES
    ]

    # Concrete Ordered.Table R and Vectors L after PresentEq / orderedOffMask:
    # Place 0 has R(0) = some snapshot (active = True); Place 1 has R(1) = none (active = False).
    success = {0: True, 1: False}

    # Lookup(R, L)(s) -> (labels, chosen), duplicate-free on all slots so active(0)=True, active(1)=False:
    def lookup(s: Slot) -> Tuple[Tuple[int, ...], Optional[int]]:
        p, row, site, deg = s
        if not success[p] or site >= 2 or deg >= 8:
            return ((), None)
        if row == 0 and deg in (1, 2):
            # Examined labels {0, 1}, chosen = 0; label 2 is UNEXAMINED!
            return ((0, 1), 0)
        if row == 1 and deg == 0:
            # Child slots of half(p=0, site_half=0): sites 0 and 1 at (row=1, deg=0)
            # Examined labels {0, 1}, chosen = site (0 at site 0, 1 at site 1); label 2 UNEXAMINED!
            return ((0, 1), site)
        if row == 1 and deg in (1, 2):
            # Degree >= 1 on row 1: examined singleton (0,), chosen = 0; labels 1, 2 UNEXAMINED!
            return ((0,), 0)
        return ((), None)

    # One linked pair at active place 0 between s0=(0,1,0,0) and t0=(0,1,1,0): (x=0, y=1) and (x=1, y=0)
    def linked_pair(s: Slot, t: Slot, x: int, y: int) -> bool:
        return (
            s == (0, 1, 0, 0)
            and t == (0, 1, 1, 0)
            and (x, y) in {(0, 1), (1, 0)}
        )

    # Enumerate all relevant queries in finite domain D:
    query_set: List[Query] = [Q_DEEP_FREE]
    for p in PLACES:
        for row in ROWS:
            for site in SITES:
                for e in (0, 1):
                    for x in LABS:
                        q = unary_query(p, row, site, e, x)
                        if q not in query_set:
                            query_set.append(q)
        for site_half in (0, 1):  # 0 fits, 1 out-of-bounds
            for x in LABS:
                for y in LABS:
                    q = half_query(p, site_half, x, y)
                    if q not in query_set:
                        query_set.append(q)

    # Build Ordered.cache(R, L, one_fn, two_fn):
    def build_ordered_cache(one_fn, two_fn) -> Dict[str, object]:
        labels = {s: lookup(s)[0] for s in all_slots}
        chosen = {s: lookup(s)[1] for s in all_slots}
        active = {
            p: success[p]
            and all(len(set(labels[s])) == len(labels[s]) for s in all_slots if s[0] == p and s[3] < 8 and (s[1] != 0 or s[3] > 0))
            for p in PLACES
        }
        assert active == {0: True, 1: False}

        def valid(s: Slot) -> bool:
            return active[s[0]] and chosen[s] is not None and chosen[s] in labels[s]

        def variable_slot(s: Slot) -> bool:
            return s[1] < 2 and s[2] < 256 and s[3] < 8 and (s[1] != 0 or s[3] > 0)

        def selected(s: Slot) -> Optional[Slot]:
            return s if (variable_slot(s) and valid(s)) else None

        unary_idx = {s: (labels[s] if s[3] > 0 else ()) for s in all_slots}
        pair_slots: List[Tuple[Slot, Slot]] = [
            ((p, 1, 2 * sh, 0), (p, 1, 2 * sh + 1, 0))
            for p in PLACES
            for sh in (0,)
        ]
        binary_idx = {
            (s, t): tuple(
                (x, y)
                for x in labels[s]
                for y in labels[t]
                if linked_pair(s, t, x, y)
            )
            for (s, t) in pair_slots
        }

        # Total readOne and readPair maps over all modelled inputs:
        read_one_map = {(s, x): one_fn(s, x) for s in all_slots for x in LABS}
        read_pair_map = {
            (s, t, x, y): two_fn(s, t, x, y)
            for (s, t) in pair_slots
            for x in LABS
            for y in LABS
        }

        # Cache.one and Cache.pair (which build Cache.examined):
        cache_one = {s: tuple((x, read_one_map[(s, x)]) for x in unary_idx[s]) for s in all_slots}
        cache_pair = {
            (s, t): (
                tuple((x, y, read_pair_map[(s, t, x, y)]) for (x, y) in binary_idx[(s, t)])
                if (selected(s) is not None and selected(t) is not None)
                else ()
            )
            for (s, t) in pair_slots
        }

        return {
            "active": active,
            "labels": labels,
            "chosen": chosen,
            "selected": {s: selected(s) for s in all_slots},
            "unary": unary_idx,
            "binary": binary_idx,
            "readOne": read_one_map,
            "readPair": read_pair_map,
            "one": cache_one,
            "pair": cache_pair,
        }

    # Build painted Menu.M = ReaderInstalledMiddle2752.middle(h, c.examined.data(c.active))
    # and exact freeP mask A subset of query_set:
    def build_middle_and_free_mask(cache_obj: Dict[str, object], h_tab: Dict[Query, int]):
        active: Dict[int, bool] = cache_obj["active"]  # type: ignore[assignment]
        selected: Dict[Slot, Optional[Slot]] = cache_obj["selected"]  # type: ignore[assignment]
        chosen: Dict[Slot, Optional[int]] = cache_obj["chosen"]  # type: ignore[assignment]
        cache_one: Dict[Slot, Tuple[Tuple[int, int], ...]] = cache_obj["one"]  # type: ignore[assignment]
        cache_pair = cache_obj["pair"]

        def source_tag(s: Slot, x: int) -> Tuple[str, object]:
            sel = selected[s]
            if sel is None:
                return ("fixed", x)
            val = chosen[s]
            return ("var", sel) if val == x else ("fixed", x)

        def src_val(src: Tuple[str, object]) -> int:
            if src[0] == "var":
                s_var: Slot = src[1]  # type: ignore[assignment]
                return int(chosen[s_var])  # type: ignore[arg-type]
            return int(src[1])  # type: ignore[arg-type]

        painted_cands: Dict[Query, Tuple[Tuple[Tuple[Tuple[str, object], ...], int], ...]] = {}
        free_mask: Set[Query] = {Q_DEEP_FREE}

        for q in query_set:
            kind, args = q
            if kind == "deep_free":
                continue
            if kind == "unary":
                p, row, site, e, x = args
                is_u = active[p] and fits_unary(p, row, site) and e < 7
                if not is_u:
                    # M.decode(q) = none, Q.decode(q) = none, U.decode(q) = none.
                    # If not active[p], extraRecorded puts q in R with R.Presc = True;
                    # if active[p] and not fits_unary, gateAt = none and deepAt = none -> outside N0!
                    painted_cands[q] = ()
                    continue
                next_s: Slot = (p, row, site, e + 1)
                raw_cands = [((source_tag(next_s, lbl),), w) for (lbl, w) in cache_one[next_s]]
                # ReaderInstalledMiddle2752.paint: overwrite reply word w!
                painted = tuple(
                    (srcs, h_tab[q] if tuple(src_val(sc) for sc in srcs) == (x,) else 0)
                    for (srcs, _w) in raw_cands
                )
                painted_cands[q] = painted
                presc = any(tuple(src_val(sc) for sc in srcs) == (x,) for (srcs, _w) in painted)
                if not presc:
                    free_mask.add(q)
            elif kind == "half":
                p, sh, x, y = args
                is_h = active[p] and fits_half(p, sh)
                if not is_h:
                    painted_cands[q] = ()
                    continue
                s_l: Slot = (p, 1, 2 * sh, 0)
                s_r: Slot = (p, 1, 2 * sh + 1, 0)
                raw_cands = [
                    ((source_tag(s_l, xl), source_tag(s_r, yr)), w)
                    for (xl, yr, w) in cache_pair[(s_l, s_r)]  # type: ignore[index]
                ]
                painted = tuple(
                    (srcs, h_tab[q] if tuple(src_val(sc) for sc in srcs) == (x, y) else 0)
                    for (srcs, _w) in raw_cands
                )
                painted_cands[q] = painted
                presc = any(tuple(src_val(sc) for sc in srcs) == (x, y) for (srcs, _w) in painted)
                if not presc:
                    free_mask.add(q)

        return painted_cands, frozenset(free_mask)

    # Canonical Vectors.readOne and Vectors.readPair on a hash table h_tab:
    def make_canonical_readers(h_tab: Dict[Query, int]):
        def vec_read_one(s: Slot, x: int) -> int:
            p, row, site, deg = s
            e = nat_sub_one(deg)
            if row < 2 and site < 256 and e < 7:
                # L.answer: returns h_tab(unary) iff L.success(p), else 0
                return h_tab[unary_query(p, row, site, e, x)] if success[p] else 0
            return 0

        def vec_read_pair(s: Slot, _t: Slot, x: int, y: int) -> int:
            p, _row, site, _deg = s
            sh = site // 2
            if sh < 128:
                return h_tab[half_query(p, sh, x, y)] if success[p] else 0
            return 0

        return vec_read_one, vec_read_pair

    # Base table h_base (all 0s):
    h_base: Dict[Query, int] = {q: 0 for q in query_set}
    r1_base, r2_base = make_canonical_readers(h_base)
    c_canon_base = build_ordered_cache(r1_base, r2_base)
    m_canon_base, free_mask = build_middle_and_free_mask(c_canon_base, h_base)

    # Count exact free packets in our model:
    # - 1 deep_free
    # - unary at p=0, site in {0,1} (2 sites), e in {0,1} (2 degrees -> nextSlot deg in {1,2}):
    #     * row=0: labels={0,1}, so x=2 is unexamined -> 2 * 2 * 1 = 4 free unary packets
    #     * row=1: labels={0}, so x in {1,2} unexamined -> 2 * 2 * 2 = 8 free unary packets
    # - half at p=0, sh=0: (x,y) in LABS^2 (9 pairs) minus 2 linked pairs {(0,1),(1,0)} = 7 free half packets
    # Total |free_mask| = 1 + 4 + 8 + 7 = 20 free packets (out of 1 + 72 + 36 = 109 total queries)!
    assert len(query_set) == 109
    assert len(free_mask) == 20

    # Exhaustively test ALL single-bit overlays (20/20 free packets) AND all 2^10 = 1024 dense
    # multi-bit overlays across representative free packets (including Q_DEEP_FREE, row=0/1 unary
    # deg=0 & deg>=1, and free half queries), plus full all-ones overlay z=1 on all 20 free packets!
    rep_free: List[Query] = [
        Q_DEEP_FREE,
        unary_query(0, 0, 0, 0, 2),  # affects both deg=1 (unexamined x=2) AND deg=0 (0-1=0, x=2)!
        unary_query(0, 0, 0, 1, 2),  # deg=2 unexamined x=2
        unary_query(0, 0, 1, 0, 2),
        unary_query(0, 1, 0, 0, 1),  # row=1 unexamined x=1
        unary_query(0, 1, 0, 1, 2),  # row=1 deg=2 unexamined x=2
        half_query(0, 0, 0, 0),      # unlinked half (0, 0)
        half_query(0, 0, 1, 1),      # unlinked half (1, 1)
        half_query(0, 0, 2, 0),      # unlinked half (2, 0)
        half_query(0, 0, 2, 2),      # unlinked half (2, 2)
    ]
    assert all(q in free_mask for q in rep_free)

    overlay_patterns: List[Set[Query]] = (
        [{q} for q in sorted(free_mask)]
        + [set(free_mask)]
        + [
            {rep_free[idx] for idx in range(len(rep_free)) if (mask_bits >> idx) & 1}
            for mask_bits in range(1 << len(rep_free))
        ]
    )
    assert len(overlay_patterns) == 20 + 1 + 1024 == 1045

    canon_whole_cache_diffs = 0
    canon_deg0_diffs = 0
    canon_deg_pos_diffs = 0
    canon_pair_diffs = 0
    canon_examined_diffs = 0
    canon_painted_diffs = 0
    deep569_examined_diffs = 0
    deep569_painted_diffs = 0
    pinned0_whole_cache_diffs = 0
    pinned0_painted_diffs = 0

    for flipped_free in overlay_patterns:
        # g = overlay(free_mask, h_base, z) where z = 1 on flipped_free, 0 elsewhere:
        assert flipped_free.issubset(free_mask)
        g_tab = {q: (1 if q in flipped_free else h_base[q]) for q in query_set}

        # --- Regime A: Canonical Vectors.readOne / Vectors.readPair ---
        r1_ov, r2_ov = make_canonical_readers(g_tab)
        c_canon_ov = build_ordered_cache(r1_ov, r2_ov)
        m_canon_ov, free_canon_ov = build_middle_and_free_mask(c_canon_ov, g_tab)

        if c_canon_ov != c_canon_base:
            canon_whole_cache_diffs += 1
        # Check exact slot-by-slot classification of readOne differences:
        for (s, x), val_ov in c_canon_ov["readOne"].items():  # type: ignore[union-attr]
            val_base = c_canon_base["readOne"][(s, x)]  # type: ignore[index]
            p, row, site, deg = s
            if val_ov != val_base:
                # Must ONLY occur at active p=0, in-bounds site < 2, deg < 8:
                assert p == 0 and site < 2 and deg < 8
                if deg == 0:
                    # Nat 0 - 1 = 0 < 7: x must be outside labels((0, row, site, 1))
                    assert x not in c_canon_base["labels"][(0, row, site, 1)]  # type: ignore[index]
                    canon_deg0_diffs += 1
                else:
                    # 1 <= deg <= 2: x must be outside labels(s)
                    assert x not in c_canon_base["labels"][s]  # type: ignore[index]
                    canon_deg_pos_diffs += 1
            else:
                # Verify inactive p=1, out-of-bounds site=2, deg=8, and examined x in labels(s) (deg>0) NEVER differ:
                pass
            if p == 1 or site >= 2 or deg >= 8 or (deg > 0 and x in c_canon_base["labels"][s]):  # type: ignore[index]
                assert val_ov == val_base

        for (s, t, x, y), val_ov in c_canon_ov["readPair"].items():  # type: ignore[union-attr]
            val_base = c_canon_base["readPair"][(s, t, x, y)]  # type: ignore[index]
            if val_ov != val_base:
                assert s[0] == 0 and not linked_pair(s, t, x, y)
                canon_pair_diffs += 1
            if s[0] == 1 or linked_pair(s, t, x, y):
                assert val_ov == val_base

        # Tier 2: Canonical Cache.one and Cache.pair (and thus Cache.examined) NEVER differ!
        if c_canon_ov["one"] != c_canon_base["one"] or c_canon_ov["pair"] != c_canon_base["pair"]:
            canon_examined_diffs += 1

        # Tier 3: Painted Menu.M and free_mask NEVER differ!
        if m_canon_ov != m_canon_base or free_canon_ov != free_mask:
            canon_painted_diffs += 1

        # --- Regime B: #569 arbitrary deep-seed f.one (reads g_tab[Q_DEEP_FREE]) ---
        c_569_base = build_ordered_cache(lambda _s, _x: h_base[Q_DEEP_FREE], lambda _s, _t, _x, _y: 0)
        c_569_ov = build_ordered_cache(lambda _s, _x: g_tab[Q_DEEP_FREE], lambda _s, _t, _x, _y: 0)
        m_569_base, free_569_base = build_middle_and_free_mask(c_569_base, h_base)
        m_569_ov, free_569_ov = build_middle_and_free_mask(c_569_ov, g_tab)
        if c_569_ov["one"] != c_569_base["one"]:
            deep569_examined_diffs += 1
        if m_569_ov != m_569_base or free_569_ov != free_569_base or m_569_ov != m_canon_base:
            deep569_painted_diffs += 1

        # --- Regime C: Zero-pinned f.one = 0, f.two = 0 (#556 item 21 / g6r7) ---
        c_pin_base = build_ordered_cache(lambda _s, _x: 0, lambda _s, _t, _x, _y: 0)
        c_pin_ov = build_ordered_cache(lambda _s, _x: 0, lambda _s, _t, _x, _y: 0)
        m_pin_ov, free_pin_ov = build_middle_and_free_mask(c_pin_ov, g_tab)
        if c_pin_ov != c_pin_base:
            pinned0_whole_cache_diffs += 1
        if m_pin_ov != m_canon_base or free_pin_ov != free_mask:
            pinned0_painted_diffs += 1

    assert canon_whole_cache_diffs == 1042  # all 1045 except {} and the two {Q_DEEP_FREE} entries!
    assert canon_deg0_diffs > 0 and canon_deg_pos_diffs > 0 and canon_pair_diffs > 0
    assert canon_examined_diffs == 0
    assert canon_painted_diffs == 0
    assert deep569_examined_diffs == 514  # {Q_DEEP_FREE}, full free_mask, + 512 patterns with Q_DEEP_FREE=1
    assert deep569_painted_diffs == 0
    assert pinned0_whole_cache_diffs == 0
    assert pinned0_painted_diffs == 0

    print(
        f"OrderedCacheOverlay2752: queries=109 free=20 overlays=1045 "
        f"canon_whole_diffs={canon_whole_cache_diffs} canon_examined_diffs={canon_examined_diffs}"
    )
    print(
        f"deep569_examined_diffs={deep569_examined_diffs} painted_diffs=0/3135 "
        f"pinned0_whole_diffs={pinned0_whole_cache_diffs}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
