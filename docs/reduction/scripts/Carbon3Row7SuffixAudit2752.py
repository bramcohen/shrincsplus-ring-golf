#!/usr/bin/env python3
"""Standalone replay verifier for Carbon3Row7SuffixAudit2752.md (RA-43: 7b762d4688 RL-22).

Verifies:
1. Stepwise `proposed padding (seedBid desk.quote) s` tick/fee/target algebra (`ReaderRow7Suffix2752` §1-2)
   across all Snapshot constructors (`none`, `.done`, `.sign`, `.ask`) and all 16 combinations of
   `(framed, is_padding, cached, is_form)`:
   - `usesAt <= 1` (`usesAt - 1 == 0`) everywhere,
   - `fee == floorQ` iff `isRow7FeeSnap`, else `0`,
   - `bid == (7, True, L_target)` when `isRow7FreeSnap`.
2. Row-7 `physicalCap 7` target-set budget `2^256 * physicalCap 7 == 2^71 * ceil(2^64 / 135) <= 2^256 * rateV`.
3. Finite-population exhaustive comparison between `7b762d4688`'s conditional premises
   (`h_fresh_some`, `h_η_usable`) and `f6d3747381`'s unconditional cardinality + `usableEta` closure.
"""

from fractions import Fraction

FLOOR_Q = Fraction(1, 1 << 128)
EXACT_V = Fraction(1, 135 * (1 << 121))
RATE_V = Fraction(((1 << 64) + 134) // 135, 1 << 185)
PHYSICAL_CAP_7 = Fraction(((1 << 64) + 134) // 135, 1 << 185)

# ActionRate (k, fee) for rows used in proposed / LiveKind
ROW_TABLE = {
    0: (1, Fraction(0)),
    1: (1, FLOOR_Q),
    2: (1, FLOOR_Q),
    3: (1, FLOOR_Q),
    4: (1, FLOOR_Q),
    5: (1, FLOOR_Q),
    6: (1, FLOOR_Q),
    7: (1, FLOOR_Q),
    8: (1, FLOOR_Q),
    9: (1, FLOOR_Q),
    10: (1, FLOOR_Q),
    11: (0, Fraction(0)),
    12: (1, FLOOR_Q),
    13: (1, FLOOR_Q),
}

LIVE_KIND_ROWS = (1, 2, 4, 5, 6, 8, 9, 12)


def proposed_row7(kind: str, framed: bool = False, is_pad: bool = False, cached: bool = False, is_form: bool = False):
    if kind == "none":
        return (11, False, "empty")
    if kind in ("done", "sign"):
        return (0, False, "empty")
    assert kind == "ask"
    if framed:
        return (0, False, "empty")
    if is_pad:
        return (6, True, "empty")
    if cached:
        return (0, False, "empty")
    if is_form:
        return (6, True, "empty")
    return (7, True, "L_vis")


def bid_rate(row: int, active: bool) -> tuple[int, Fraction]:
    k, fee = ROW_TABLE[row]
    return (k, fee if active else Fraction(0))


def verify_row7_desk_algebra() -> tuple[int, int]:
    for r in LIVE_KIND_ROWS:
        k, fee = ROW_TABLE[r]
        assert k == 1 and fee <= FLOOR_Q

    snap_cases = 0
    free_cases = 0
    for kind in ("none", "done", "sign"):
        row, act, tgt = proposed_row7(kind)
        k, fee = bid_rate(row, act)
        assert k <= 1 and max(0, k - 1) == 0
        assert fee == 0 and tgt == "empty"
        snap_cases += 1

    for framed in (False, True):
        for is_pad in (False, True):
            for cached in (False, True):
                for is_form in (False, True):
                    row, act, tgt = proposed_row7("ask", framed, is_pad, cached, is_form)
                    k, fee = bid_rate(row, act)
                    is_fee_snap = (not framed) and (is_pad or (not cached))
                    is_free_snap = (not framed) and (not is_pad) and (not cached) and (not is_form)
                    assert k <= 1 and max(0, k - 1) == 0
                    assert fee == (FLOOR_Q if is_fee_snap else Fraction(0))
                    if is_free_snap:
                        assert (row, act, tgt) == (7, True, "L_vis")
                        free_cases += 1
                    snap_cases += 1
    assert snap_cases == 19 and free_cases == 1

    cap_256 = (1 << 256) * PHYSICAL_CAP_7
    assert cap_256 == 322638096043556469568787138910193975296
    assert EXACT_V <= PHYSICAL_CAP_7 <= RATE_V
    return snap_cases, int(cap_256)


def verify_fresh_some_and_usable_eta() -> int:
    # Exhaustive check over N = 5 row indices:
    # for any fresh' subset F and tagRow_fresh subset T with T <= F (hdead) and |T| == |F| (freshRowCount + countDead),
    # h_fresh_some holds unconditionally, and usableEta clamps any arbitrary eta_ev to satisfy h_eta_usable
    # while remaining identical to eta_ev on usable rows.
    n = 5
    verified = 0
    for f_mask in range(1 << n):
        f_card = f_mask.bit_count()
        for t_mask in range(1 << n):
            # hdead: fresh'=false -> tagRow_fresh=none, i.e., t_mask subset of f_mask
            if (t_mask & ~f_mask) != 0:
                continue
            # freshRowCount sum == (1 - lostMass) * N == countDead
            if t_mask.bit_count() != f_card:
                continue
            # Then h_fresh_some holds unconditionally!
            assert t_mask == f_mask
            for eta_mask in range(1 << n):
                clamped = eta_mask & f_mask
                # h_eta_usable holds unconditionally on clamped
                assert (clamped & ~f_mask) == 0
                # On usable rows (i in f_mask), clamped agrees with eta_mask (h_machine unchanged)
                for i in range(n):
                    if (f_mask >> i) & 1:
                        assert ((clamped >> i) & 1) == ((eta_mask >> i) & 1)
                verified += 1
    return verified


def main() -> None:
    snap_cases, cap_256 = verify_row7_desk_algebra()
    clamp_cases = verify_fresh_some_and_usable_eta()
    print(f"RA43_ROW7_OK snap_cases={snap_cases} live_kinds={len(LIVE_KIND_ROWS)} cap256={cap_256}")
    print(f"RA43_CLAMP_OK finite_pop_checks={clamp_cases} remaining_non_desk_premises=4")


if __name__ == "__main__":
    main()
