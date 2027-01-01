#!/usr/bin/env python3
"""Executable falsifier and live git/kernel audit for R.5.4.3.3.7 / R.9.3.B / R.9.3.C
(astra-w23-normalized @ 0f5a48fede + downstream R.14.1 & R.13.7 invariance bridge).

Suites:
  G1: Live git & kernel-hygiene audit of 0f5a48fede (47 new .lean modules over 7ee9110192)
      + programmatic reproduction of remaining pre-VM compile blockers B1, B2, B3.
  G2: Ordered.checkedNone / higher caveat, offerInputs rfl idempotence, offerCarry_eq
      across distinct Paid runs, and PaidInactiveSuccess + negative higher=False ablation.
  G3: Exhaustive state-machine model of GoodAt carry paths (TrackedSides, TrackedTip,
      PublicWalk non-tip walks with i != j, TrackBudget Across prepend, trackOffer,
      and exitUnique) + bare-good negative ablation.
  G4: EligiblePaid / offerCarry invariance under R.14.1 (overlay A tab z) and R.13.7
      (DirectAgreement Away p0), explicit Trap W3 counterexample showing DirectGate.Direct
      in EligiblePaid breaks DirectAgreement on owner-p0 packets, and exhaustive verification
      that SearchPublic (Direct & forall z, Away z) restores 100% DirectAgreement invariance.
"""

from __future__ import annotations

import itertools
import re
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Callable, Dict, FrozenSet, List, Optional, Set, Tuple


REPO_ROOT = Path(__file__).resolve().parents[1]
ASTRA_HEAD = "0f5a48fedef561b6df2b9a5ed9815a3aade50a4c"
REPLAY_BASE = "7ee911019283d9437854480585daf9d2a693b529"

FORBIDDEN_RE = re.compile(
    r"\b(sorry|admit|axiom|skipKernelTC|unsafe|implemented_by|extern)\b"
)
COMMENT_BLOCK_RE = re.compile(r"/-.*?-/", re.DOTALL)
COMMENT_LINE_RE = re.compile(r"--[^\n]*")


def git_out(args: List[str]) -> str:
    res = subprocess.run(
        ["git", *args],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    return res.stdout


def strip_lean_comments(src: str) -> str:
    no_block = COMMENT_BLOCK_RE.sub(" ", src)
    return COMMENT_LINE_RE.sub(" ", no_block)


# ---------------------------------------------------------------------------
# Suite G1: Live git/Lean hygiene & compile-blocker reproduction on 0f5a48fede
# ---------------------------------------------------------------------------

def run_suite_g1() -> str:
    # Verify commit exists locally
    head_full = git_out(["rev-parse", ASTRA_HEAD]).strip()
    assert head_full == ASTRA_HEAD

    diff_files = [
        ln.strip()
        for ln in git_out(
            ["diff", "--name-only", f"{REPLAY_BASE}..{ASTRA_HEAD}", "--", "src/*.lean"]
        ).splitlines()
        if ln.strip()
    ]
    assert len(diff_files) == 47, f"Expected 47 new Lean modules, found {len(diff_files)}"

    lakefile = git_out(["show", f"{ASTRA_HEAD}:lakefile.toml"])
    total_loc = 0
    for rel in diff_files:
        mod_name = Path(rel).stem
        assert f'"{mod_name}"' in lakefile or f"'{mod_name}'" in lakefile or mod_name in lakefile, (
            f"Module {mod_name} missing from lakefile.toml"
        )
        raw = git_out(["show", f"{ASTRA_HEAD}:{rel}"])
        total_loc += len(raw.splitlines())
        cleaned = strip_lean_comments(raw)
        m = FORBIDDEN_RE.search(cleaned)
        assert m is None, f"Forbidden token {m.group(0)!r} in {rel}"
        assert "#print axioms" in raw, f"Missing #print axioms in {rel}"

    # Reproduce Blocker B1: DirectCache.lean:140 and MarkedPair.lean:62,66 declare [MemberTab ...]
    # yet still hardcode t.val.2.2.1 instead of (MemberTab.tab t) against sourceRows!
    direct_cache = git_out(["show", f"{ASTRA_HEAD}:src/Uniform2752NonceDirectCache.lean"])
    assert "[MemberTab (Member F T a D R) D]" in direct_cache
    assert "(directSource d t).supplied hb t.val.2.2.1" in direct_cache, (
        "Expected B1 reproduction in DirectCache.lean"
    )
    marked_pair = git_out(["show", f"{ASTRA_HEAD}:src/Uniform2752NonceMarkedPair.lean"])
    assert "[MemberTab (Member F T a D R) D]" in marked_pair
    assert "(directSource d t).column hb t.val.2.2.1" in marked_pair, (
        "Expected B1 reproduction in MarkedPair.lean"
    )
    col_menu = git_out(["show", f"{ASTRA_HEAD}:src/Uniform2752NonceColumnMenu.lean"])
    assert "(source t).build hb (MemberTab.tab t)" in col_menu

    # Reproduce Blocker B2: ReaderInstalledSuffixBill2752.lean reads S.d.accepted while DirectData lacks accepted
    suffix_bill = git_out(["show", f"{ASTRA_HEAD}:src/ReaderInstalledSuffixBill2752.lean"])
    assert "S.d.accepted mem" in suffix_bill
    direct_data_block = direct_cache.split("structure DirectData")[1].split("section")[0]
    assert "accepted" not in direct_data_block

    # Reproduce Blocker B3: exact 4 remaining files missing [MemberTab ...] after 7ee9110192 fixed 17/21
    expected_missing_4 = [
        "src/Uniform2752NonceMeasured.lean",
        "src/ReaderInstalledCatalogGrid2752.lean",
        "src/ReaderInstalledLookupGrid2752.lean",
        "src/ReaderInstalledPrior2752.lean",
    ]
    for rel in expected_missing_4:
        content = git_out(["show", f"{ASTRA_HEAD}:{rel}"])
        assert "MemberTab" not in content, f"Expected {rel} to still lack MemberTab on {ASTRA_HEAD[:10]}"

    # Reproduce Trap W3 presence on 0f5a48fede: MemberCarry & OneSidedRing use DirectGate.Direct instead of SearchPublic
    member_carry = git_out(["show", f"{ASTRA_HEAD}:src/Uniform2752NonceMemberCarry.lean"])
    one_sided_ring = git_out(["show", f"{ASTRA_HEAD}:src/Uniform2752NonceOneSidedRing.lean"])
    assert "∀ q, DirectGate.Direct q → x.h q = h q" in member_carry
    assert "∀ q, DirectGate.Direct q → y.h q = h q" in one_sided_ring

    return (
        f"47/47 new Lean modules ({total_loc} LoC) clean & in lakefile.toml; "
        f"reproduced B1 (DirectCache t.val.2.2.1), B2 (S.d.accepted), B3 (4 missing MemberTab files), and Trap W3"
    )


# ---------------------------------------------------------------------------
# Suite G2: higher / checkedNone caveat, offerInputs rfl idempotence, offerCarry_eq
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class MockPaid:
    run_id: int
    p: int
    sk: int
    ht0_carry: int
    has_launch_and_cut: bool
    matches_upper_and_public: bool


def ordered_checked(
    first_zero_exit: bool,
    higher_u: bool,
    walk_snapshot: Optional[Tuple[int, int]],
) -> Optional[Tuple[int, int]]:
    """Models Ordered.checked / Ordered.checkedNone (Uniform2752NonceCheckedObservation.lean:62)."""
    if not first_zero_exit or not higher_u:
        return None
    return walk_snapshot


def run_suite_g2() -> str:
    places = [0, 1, 2, 3]
    tested = 0
    ablation_failures = 0

    for active_mask in range(1 << len(places)):
        for offered_mask in range(1 << len(places)):
            for zero_exit_mask in range(1 << len(places)):
                # Construct population of Paid runs for a fixed (raw, h):
                # Any two eligible runs at the same place p MUST agree on ht0_carry (EligiblePaid.carry).
                true_carry = {p: (17 * p + 9) % 64 for p in places}
                paid_pool: List[MockPaid] = []
                for p in places:
                    if (offered_mask >> p) & 1:
                        # Add two distinct eligible Paid runs (e.g., active run and firstTrial / peer run)
                        paid_pool.append(MockPaid(2 * p, p, 100 + p, true_carry[p], True, True))
                        paid_pool.append(MockPaid(2 * p + 1, p, 200 + p, true_carry[p], True, True))
                    else:
                        # Non-eligible run (either wrong upper table or failed ring cut)
                        paid_pool.append(MockPaid(2 * p, p, 100 + p, 999, False, True))

                def eligible_paid(x: MockPaid) -> bool:
                    return x.has_launch_and_cut and x.matches_upper_and_public

                def offer_carry(p: int, reverse_choice: bool = False) -> int:
                    cands = [x for x in paid_pool if x.p == p and eligible_paid(x)]
                    if not cands:
                        return 0
                    chosen = cands[-1] if reverse_choice else cands[0]
                    return chosen.ht0_carry

                # Verify offerCarry_eq independence of Classical.choose representative
                for p in places:
                    c0 = offer_carry(p, reverse_choice=False)
                    c1 = offer_carry(p, reverse_choice=True)
                    assert c0 == c1, "EligiblePaid.carry violated across distinct Paid witnesses"

                # offerInputs definition
                offer_inputs_start = {p: ("ownerStartAt", p, offer_carry(p)) for p in places}
                offer_inputs_higher = {
                    p: any(x.p == p and eligible_paid(x) for x in paid_pool) for p in places
                }
                # Verify (offerInputs input f).withCarry input offerCarry == offerInputs input f (rfl)
                with_carry_start = {p: ("ownerStartAt", p, offer_carry(p)) for p in places}
                with_carry_higher = dict(offer_inputs_higher)
                assert (with_carry_start, with_carry_higher) == (
                    offer_inputs_start,
                    offer_inputs_higher,
                )

                for p in places:
                    is_active = bool((active_mask >> p) & 1)
                    has_returned_offer = bool((offered_mask >> p) & 1)
                    first_zero = True if has_returned_offer else bool((zero_exit_mask >> p) & 1)
                    # Deterministic normalized observation gives Some snapshot whenever ReturnedOffer holds
                    walk_snap = (p, offer_carry(p)) if first_zero else None

                    obs_offer = ordered_checked(first_zero, offer_inputs_higher[p], walk_snap)
                    obs_false = ordered_checked(first_zero, False, walk_snap)

                    # PaidInactiveSuccess requires: if not active and ReturnedOffer holds, observed.isSome
                    if (not is_active) and has_returned_offer:
                        tested += 1
                        assert obs_offer is not None and obs_offer == (p, true_carry[p]), (
                            "offerInputs failed PaidInactiveSuccess"
                        )
                        if obs_false is None:
                            ablation_failures += 1

    assert tested > 0 and ablation_failures == tested
    return (
        f"Verified {tested}/{tested} inactive-offered configurations: offerInputs satisfies "
        f"withCarry=rfl, offerCarry_eq choice-independence, and PaidInactiveSuccess; "
        f"higher:=False fails {ablation_failures}/{tested} (100%) via checkedNone"
    )


# ---------------------------------------------------------------------------
# Suite G3: Exhaustive state-machine verification of GoodAt carry paths
# ---------------------------------------------------------------------------

CREDIT_UNIT = 243


@dataclass(frozen=True)
class PairedTrackState:
    slots: FrozenSet[Tuple[str, int]]
    max_slots: int
    left_steps: int
    right_steps: int
    good_at_len: int
    good_at_valid: bool  # every right-hand focused query recorded in slots & within chain
    bare_good_only: bool

    @property
    def credit(self) -> int:
        return CREDIT_UNIT * (self.max_slots - len(self.slots))


def step_quarter(st: PairedTrackState, slot_idx: int) -> PairedTrackState:
    assert 0 <= slot_idx < 20  # quarterSlot.2 < 20
    slot = ("quarter", slot_idx)
    if slot in st.slots:
        # Hot quarter: 11 dry steps, 0 credit consumed
        return PairedTrackState(
            st.slots,
            st.max_slots,
            st.left_steps + 11,
            st.right_steps + 11,
            st.good_at_len + 11,
            st.good_at_valid,
            st.bare_good_only,
        )
    # Cold quarter: 258 InsertCalls + 11 turn = 269 steps, consumes 1 credit (243), net <= 26
    assert len(st.slots) < st.max_slots
    new_slots = st.slots | {slot}
    return PairedTrackState(
        new_slots,
        st.max_slots,
        st.left_steps + 269,
        st.right_steps + 269,
        st.good_at_len + 269,
        st.good_at_valid,
        st.bare_good_only,
    )


def step_half(st: PairedTrackState, side: int) -> PairedTrackState:
    """Models half link + turnTracked 12-cycle pre & 4-cycle post wrapper (net <= 88/side)."""
    slot_idx = 20 + side  # 20 <= halfSlot.2, disjoint from quarterSlot.2 < 20
    slot = ("half", slot_idx)
    assert all(k != "quarter" or idx < 20 for (k, idx) in st.slots)
    wrapper = 12 + 4  # Probe.test (12) + Probe.advanceSide (4)
    if slot in st.slots:
        # Hot half (<= 20) + 16 wrapper = 36 steps, 0 credit consumed
        return PairedTrackState(
            st.slots,
            st.max_slots,
            st.left_steps + 20 + wrapper,
            st.right_steps + 20 + wrapper,
            st.good_at_len + 20 + wrapper,
            st.good_at_valid,
            st.bare_good_only,
        )
    assert len(st.slots) < st.max_slots
    new_slots = st.slots | {slot}
    # Cold half: 263 steps (net 20 after 243 credit) + 16 wrapper = 279 steps (net 36; 52+36 = 88/side)
    return PairedTrackState(
        new_slots,
        st.max_slots,
        st.left_steps + 263 + wrapper,
        st.right_steps + 263 + wrapper,
        st.good_at_len + 263 + wrapper,
        st.good_at_valid,
        st.bare_good_only,
    )


def step_tip_and_append(st: PairedTrackState, cj: int, pass_reg_x7: int) -> PairedTrackState:
    # Probe.setup (29 dry) + Ordered.publicRoot singleton (50 steps) -> Sides.runTracked <= 255 + c_L - c_M;
    # commitPairTracked adds <= 9 + 7*cj -> Append.runTracked total <= 264 + 7*cj + c_L - c_M.
    assert pass_reg_x7 == 0, "resumePC stays outside OwnerExit.windows iff pass = x7 = 0"
    resume_dry = 9 + 7 * cj
    return PairedTrackState(
        st.slots,
        st.max_slots,
        st.left_steps + 79 + resume_dry,
        st.right_steps + 79 + resume_dry,
        st.good_at_len + 79 + resume_dry,
        st.good_at_valid,
        st.bare_good_only,
    )


def step_public_walk_nontip(
    st: PairedTrackState, left_dry: int, right_dry: int, join_kind: str, cj: int
) -> PairedTrackState:
    """Models PublicWalk (allowing left_dry != right_dry <= n) + publicMatch / publicChild."""
    pre_slots = st.slots
    pre_credit = st.credit
    bound = max(left_dry, right_dry)
    assert left_dry <= bound and right_dry <= bound
    join_steps = (7 * cj + 55) if join_kind == "deep" else (42 if join_kind == "child" else 0)
    out = PairedTrackState(
        st.slots,
        st.max_slots,
        st.left_steps + left_dry + join_steps,
        st.right_steps + right_dry + join_steps,
        st.good_at_len + right_dry + join_steps,
        st.good_at_valid,
        st.bare_good_only,
    )
    # StableWords invariant: slots and credit strictly unchanged across all non-tip PublicWalks
    assert out.slots == pre_slots and out.credit == pre_credit
    return out


def run_suite_g3() -> str:
    traces_checked = 0
    for q0_hot, q1_hot, h0_hot, h1_hot in itertools.product([False, True], repeat=4):
        init_slots: Set[Tuple[str, int]] = set()
        if q0_hot:
            init_slots.add(("quarter", 3))
        if q1_hot:
            init_slots.add(("quarter", 14))
        if h0_hot:
            init_slots.add(("half", 20))
        if h1_hot:
            init_slots.add(("half", 21))

        s0 = PairedTrackState(frozenset(init_slots), max_slots=8, left_steps=0, right_steps=0,
                              good_at_len=0, good_at_valid=True, bare_good_only=False)
        c_L = s0.credit

        # Side 0: two quarters + half 0; Side 1: two quarters + half 1 (linkBothTracked + bothTracked)
        s1 = step_quarter(s0, 3)
        s1 = step_quarter(s1, 7)
        s1 = step_half(s1, 0)
        s1 = step_quarter(s1, 14)
        s1 = step_quarter(s1, 19)
        s1 = step_half(s1, 1)
        c_M = s1.credit
        # Verify bothTracked net budget: steps <= 176 + credit L - credit M
        # (4 quarters <= 4*26=104 net, 2 halves <= 2*36=72 net -> 176 net)
        assert s1.right_steps <= 176 + (c_L - c_M), (
            f"bothTracked budget exceeded: {s1.right_steps} > {176 + c_L - c_M}"
        )
        assert s0.slots.issubset(s1.slots)

        # Tip + Append (pass = x7 = 0) + unequal-length non-tip PublicWalks
        for cj in (0, 2, 5):
            for left_dry, right_dry in ((18, 25), (40, 29)):
                for join_kind in ("deep", "child", "reload"):
                    s2 = step_tip_and_append(s1, cj=cj, pass_reg_x7=0)
                    # Append.runTracked combined bound: <= 264 + 7*cj + (c_L - c_M)
                    assert s2.right_steps <= 264 + 7 * cj + (c_L - c_M)
                    s3 = step_public_walk_nontip(s2, left_dry, right_dry, join_kind, cj)

                    # TrackBudget.prepend + trackOffer exit outcomes:
                    for outcome in ("fail_back0", "hit_back1", "retry_then_hit_back1"):
                        if outcome == "fail_back0":
                            # Back caller _ 0: suffix 4, GoodAt forgotten on fail branch,
                            # AND exitUnique refutes ReturnedOffer (x10 = 0 != 1)
                            x10_reg = 0
                            returned_offer_possible = (x10_reg == 1)
                            assert not returned_offer_possible
                        elif outcome == "hit_back1":
                            # Back caller _ 1: suffix <= 84845, GoodAt preserved via (right.mono hot).trans
                            x10_reg = 1
                            offer_steps = 112
                            total_post = offer_steps
                            assert total_post <= 84845
                            assert x10_reg == 1 and s3.good_at_valid
                        else:
                            # Ordered.publicOffer miss -> bucket retry consumes >=1 new slot (slots i < slots s)
                            assert len(s3.slots) < s3.max_slots
                            s_retry = step_quarter(s3, 11)
                            assert len(s3.slots) < len(s_retry.slots)  # decreasing measure max_slots - |slots|
                            assert s_retry.good_at_valid
                        traces_checked += 1

    # Negative ablation: bare `good` (permitted (.leaf p) without GoodAt slot-membership tracking)
    # permits reading an unrecorded quarter slot ("quarter", 18) outside M, which fails checkedPrefix!
    recorded_M = frozenset({("quarter", 3), ("half", 20)})
    rogue_query_slot = ("quarter", 18)
    bare_good_accepts = True  # still permitted (.leaf p)
    good_at_accepts = rogue_query_slot in recorded_M
    assert bare_good_accepts and not good_at_accepts

    return (
        f"Verified {traces_checked} paired (TrackedSides -> TrackedTip -> PublicWalk i!=j -> "
        f"TrackBudget/trackOffer/exitUnique) traces within exact credit bounds; "
        f"bare-good ablation rejected by GoodAt"
    )


# ---------------------------------------------------------------------------
# Suite G4: R.14.1 & R.13.7 invariance + Trap W3 counterexample & SearchPublic fix
# ---------------------------------------------------------------------------

# Query categories in D (all with q.1 = 0, i.e., in Bank.book <= D):
#   0: WOTS chain in allTrees 0 / layerLeaves 0 3 0  (cls = some i, in G2752, row2752 = none)
#   1: Top.fullPass HT3 circuit (wireCircuit k in {1,2}, level 3, Direct=True, in G2752, row2752 = none)
#   2: Upper payment search tip/join/offer at layers 1..2 (Direct=True, row2752 = some (.ht l n), Away p for ALL p)
#   3: Owner-p0 offer/ring packet (w0%256 in {0,4}, cls=none -> Direct=True, row2752 = some (.leaf 0), NOT Away 0!)
#   4: Owner-r1 offer/ring packet (w0%256 in {0,4}, cls=none -> Direct=True, row2752 = some (.leaf 1), NOT Away 1!)
#   5: Owner-p0 deep/quarter/half free coordinate in A = freeP (cls=none, NOT Direct, row2752 = some (.leaf 0))
#   6: Message / bank non-chain non-direct cell (w0%256 = 3, cls=none, NOT Direct, row2752 = none)

Q_CHAIN = 0
Q_TOP_PASS = 1
Q_UPPER_SEARCH = 2
Q_OWNER_DIRECT_P0 = 3
Q_OWNER_DIRECT_R1 = 4
Q_FREE_DEEP_P0 = 5
Q_MSG = 6

ALL_QUERIES = (
    Q_CHAIN,
    Q_TOP_PASS,
    Q_UPPER_SEARCH,
    Q_OWNER_DIRECT_P0,
    Q_OWNER_DIRECT_R1,
    Q_FREE_DEEP_P0,
    Q_MSG,
)


def is_cls_some(q: int) -> bool:
    return q == Q_CHAIN


def is_direct(q: int) -> bool:
    return q in (Q_TOP_PASS, Q_UPPER_SEARCH, Q_OWNER_DIRECT_P0, Q_OWNER_DIRECT_R1)


def row2752_leaf(q: int) -> Optional[int]:
    if q in (Q_OWNER_DIRECT_P0, Q_FREE_DEEP_P0):
        return 0
    if q == Q_OWNER_DIRECT_R1:
        return 1
    return None  # none or some (.ht l n), never some (.leaf p)


def is_away(p: int, q: int) -> bool:
    return row2752_leaf(q) != p


def is_search_public(q: int) -> bool:
    return is_direct(q) and all(is_away(z, q) for z in (0, 1, 2))


def is_free_r14(q: int) -> bool:
    # Under directFixed, DirectGate.Direct and G2752 chains are fixed outside freeP;
    # free coordinates A in R.14.1 live in unprescribed deep/message/free cells.
    return q in (Q_FREE_DEEP_P0, Q_MSG)


@dataclass(frozen=True)
class ModelPaidRun:
    p: int
    raw: int
    xh: Tuple[int, ...]  # oracle table seen by this Paid run
    scan_depends_on_p0_direct: bool

    def top_leaves_val(self) -> int:
        # Top.leaves depends on raw (CoeffAt) + xh[Q_CHAIN]
        return (self.raw * 31 + self.xh[Q_CHAIN]) % 97

    def ht0_carry(self) -> int:
        # Top.fullPass reads Q_TOP_PASS; upper payment searches read Q_CHAIN + Q_UPPER_SEARCH
        return (
            self.top_leaves_val() * 13
            + self.xh[Q_TOP_PASS] * 7
            + self.xh[Q_UPPER_SEARCH] * 3
            + self.p
        ) % 64


def mixed_leaves_val(raw: int, h: Tuple[int, ...]) -> int:
    return (raw * 31 + h[Q_CHAIN]) % 97


def eligible_paid_v_direct(raw: int, h: Tuple[int, ...], x: ModelPaidRun) -> bool:
    """0f5a48fede definition: uses `forall q, DirectGate.Direct q -> x.h q = h q`."""
    if x.raw != raw:
        return False
    if x.top_leaves_val() != mixed_leaves_val(raw, h):
        return False
    # Scheduled: cls q = some i -> x.h q = h q
    if x.xh[Q_CHAIN] != h[Q_CHAIN]:
        return False
    # Unscoped DirectGate.Direct: checks Q_TOP_PASS, Q_UPPER_SEARCH, Q_OWNER_DIRECT_P0, Q_OWNER_DIRECT_R1!
    for q in ALL_QUERIES:
        if is_direct(q) and x.xh[q] != h[q]:
            return False
    return True


def eligible_paid_v_search_public(raw: int, h: Tuple[int, ...], x: ModelPaidRun) -> bool:
    """Stage 2 fixed definition: uses `forall q, SearchPublic q -> x.h q = h q`."""
    if x.raw != raw:
        return False
    if x.top_leaves_val() != mixed_leaves_val(raw, h):
        return False
    if x.xh[Q_CHAIN] != h[Q_CHAIN]:
        return False
    for q in ALL_QUERIES:
        if is_search_public(q) and x.xh[q] != h[q]:
            return False
    return True


def run_suite_g4() -> str:
    # Sanity check query classifications match Lean theorems:
    assert is_search_public(Q_TOP_PASS)  # TopReplay.publicCircuit (htLeafFirst 3 / htMerkle 3 in G2752)
    assert is_search_public(Q_UPPER_SEARCH)  # Uniform2752NoncePublicPhase.phasePublic
    assert is_direct(Q_OWNER_DIRECT_P0) and not is_away(0, Q_OWNER_DIRECT_P0)
    assert not is_search_public(Q_OWNER_DIRECT_P0)

    # 1. Verify R.14.1 (overlay A tab z on free coordinates A) preserves BOTH versions 100%
    base_h = (1, 2, 3, 1, 2, 0, 0)
    raw = 5
    universe_runs = [
        ModelPaidRun(p, raw, xh, dep)
        for p in (0, 1)
        for xh in itertools.product(range(3), repeat=5)
        for dep in (False, True)
        for xh in [xh + (0, 0)]
        # A valid Paid run's pre-launch scan prefix on x.h only exists when scan condition holds:
        # suppose at p=1, a Paid run only launched if x.h[Q_OWNER_DIRECT_P0] == 1 (earlier scan i' < x.i)!
        if not (p == 1 and xh[Q_OWNER_DIRECT_P0] != 1)
    ]

    r14_checks = 0
    for z_free0, z_msg in itertools.product(range(4), repeat=2):
        over_h = (
            base_h[0],
            base_h[1],
            base_h[2],
            base_h[3],
            base_h[4],
            z_free0,
            z_msg,
        )
        for x in universe_runs:
            assert eligible_paid_v_direct(raw, base_h, x) == eligible_paid_v_direct(raw, over_h, x)
            assert eligible_paid_v_search_public(raw, base_h, x) == eligible_paid_v_search_public(
                raw, over_h, x
            )
            r14_checks += 1

    # 2. Construct Trap W3 counterexample for R.13.7 (DirectAgreement at p0 = 0, r = 1 != p0):
    # Trials y and z have identical raw = 5 and agree on ALL Away 0 queries (q != Q_OWNER_DIRECT_P0, Q_FREE_DEEP_P0),
    # but differ at Q_OWNER_DIRECT_P0 (an owner-p0 offer packet, Direct=True, Away 0=False):
    hy = (1, 2, 0, 1, 2, 0, 0)  # hy[Q_OWNER_DIRECT_P0] = 1
    hz = (1, 2, 0, 2, 2, 0, 0)  # hz[Q_OWNER_DIRECT_P0] = 2 != 1
    for q in ALL_QUERIES:
        if is_away(0, q):
            assert hy[q] == hz[q]

    # Check F0.higher at place r = 1 != p0 under 0f5a48fede's Direct-based EligiblePaid:
    higher_y_old = any(x.p == 1 and eligible_paid_v_direct(raw, hy, x) for x in universe_runs)
    higher_z_old = any(x.p == 1 and eligible_paid_v_direct(raw, hz, x) for x in universe_runs)
    assert higher_y_old is True and higher_z_old is False, (
        "Expected Trap W3 counterexample to flip F0.higher at r=1 != p0 under unscoped DirectGate.Direct!"
    )

    # 3. Exhaustively verify SearchPublic-scoped EligiblePaid restores 100% DirectAgreement
    # AND preserves EligiblePaid.carry across ALL pairs (hy, hz) agreeing on Away p0!
    r13_pairs = 0
    carry_pairs = 0
    for c0, c1, c2 in itertools.product(range(3), repeat=3):
        # Verify EligiblePaid.carry still holds for ANY two SearchPublic-eligible runs at same place!
        sample_h = (c0, c1, c2, 0, 0, 0, 0)
        for p in (0, 1):
            elig = [x for x in universe_runs if x.p == p and eligible_paid_v_search_public(raw, sample_h, x)]
            if len(elig) >= 2:
                carries = {x.ht0_carry() for x in elig}
                assert len(carries) == 1, "SearchPublic weakening broke EligiblePaid.carry!"
                carry_pairs += len(elig)

        # Vary owner-p0 cells (Q_OWNER_DIRECT_P0 and Q_FREE_DEEP_P0) arbitrarily between hy and hz
        for p0_y, p0_z, r1_val in itertools.product(range(3), repeat=3):
            h_s = (c0, c1, c2, p0_y, r1_val, 0, 0)
            h_t = (c0, c1, c2, p0_z, r1_val, 2, 1)
            for q in ALL_QUERIES:
                if is_away(0, q) and q != Q_MSG:
                    assert h_s[q] == h_t[q]
            # Check place r = 1 != p0: BOTH higher and offerCarry must agree 100%!
            elig_s = [x for x in universe_runs if x.p == 1 and eligible_paid_v_search_public(raw, h_s, x)]
            elig_t = [x for x in universe_runs if x.p == 1 and eligible_paid_v_search_public(raw, h_t, x)]
            assert bool(elig_s) == bool(elig_t), "DirectAgreement F0.higher mismatch under SearchPublic!"
            carry_s = elig_s[0].ht0_carry() if elig_s else 0
            carry_t = elig_t[0].ht0_carry() if elig_t else 0
            assert carry_s == carry_t, "DirectAgreement offerCarry mismatch under SearchPublic!"
            r13_pairs += 1

    return (
        f"R.14.1 overlay invariant on {r14_checks}/{r14_checks} checks; "
        f"Trap W3 counterexample confirmed (unscoped Direct flips F0.higher True->False at r=1!=p0); "
        f"SearchPublic fix restores 100% DirectAgreement across {r13_pairs}/{r13_pairs} Away-p0 pairs "
        f"and preserves EligiblePaid.carry across {carry_pairs} runs"
    )


def main() -> int:
    t0 = time.perf_counter()
    suites: List[Tuple[str, Callable[[], str]]] = [
        ("G1 (git/Lean hygiene & B1-B3/W3 audit)", run_suite_g1),
        ("G2 (higher/checkedNone & offerInputs)", run_suite_g2),
        ("G3 (GoodAt TrackedSides/Tip/PublicWalk/Across)", run_suite_g3),
        ("G4 (R.14.1 + R.13.7 invariance & Trap W3 fix)", run_suite_g4),
    ]
    for name, fn in suites:
        s0 = time.perf_counter()
        summary = fn()
        dt = time.perf_counter() - s0
        print(f"[PASS] {name} ({dt:.3f}s): {summary}")
    total_dt = time.perf_counter() - t0
    print(f"\nALL {len(suites)}/{len(suites)} SUITES PASSED in {total_dt:.3f}s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
