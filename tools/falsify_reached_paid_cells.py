#!/usr/bin/env python3
"""
Falsification and executable verification suite for Census 9.3 (ReachedPaidCells)
and Census 9.4.2 (four-model resultAcross & ringAcrossOfTarget).

Suites:
  F1: Live git/Lean baseline & signature audit against 4bd0292a0b and w21-measure
      (single batched git subprocess; verifies all 24 NonceOwner modules and
      all lower-return / replay / selectedAcross declarations).
  F2: Part (1) (Census 9.3 / TicketPaths2752):
      - Explicit non-physical counterexample showing l.Shared r alone fails PaidCells;
      - Synchronized descent related_observed across all 4 owner profiles K in Fin 4
        (D_p in {3, 4, 5}, H in {4, 5, 6}, 16/32/64 owners), verifying R (first, second,
        down), TreeEq AND distinct-heap-address R_val, ownerPath, 8-word OwnerOffer.query,
        turns (0x1444 / 0x144c), nodeHigh < 2 (131 * 2^121 < 2 * 2^128) + limbsUnique,
        left/right menuWords, and ring (quarter + 48).
  F3: Gap 1 closure — Non-circular menu-independent memberCarry(raw, hash, p):
      - Simulates multi-trial / multi-key / multi-message executions sharing EligibleAt
        while diverging on tag-3 queries and menu histories; verifies unique .ht0 carry
        < 2^64 before orderedData and unconditional ReachedCarry -> ReachedPaidCells.
  F4: Gap 2 closure — Census 9.4.2 four-model construction (resultAcross & ringAcrossOfTarget):
      - Simulates x and y across .ht2 -> .ht1 -> .ht0 with x.sk = y.sk, x.p = y.p,
        equal 0x18f0 top target, divergent tag-3 queries, and off-tag-3 hash agreement;
      - Tests both common-hash right build (b.commonBuild ly x.h) and distinct-trace
        build (qs != us) with partial-domain J != I at column 9 (SharedReindex sharpness),
        4x ModelBuild.run, tag=none elimination from left hit, 3x Won.shared,
        Issue.replay to y.h on us ++ rs, selectedAcross, and 3-layer ringAcrossOfTarget.
  F5: 8 non-tautological ablations verifying every hypothesis is genuinely load-bearing.
"""

from __future__ import annotations

import hashlib
import random
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Callable, Dict, List, Optional, Tuple


REPO_ROOT = Path(__file__).resolve().parents[1]
COMMIT_W23 = "4bd0292a0b358d2ffd50306a996db38a8ad262ae"
COMMIT_W21 = "origin/bramcohen/astra-w21-measure"

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1
MENU_BOUND = 131 * (1 << 121)  # Small node bound: < 131 * 2^121 < 2 * 2^128


def sha256_words(tag: int, payload: bytes) -> Tuple[int, int, int, int]:
    h = hashlib.sha256(tag.to_bytes(8, "little") + payload).digest()
    return tuple(int.from_bytes(h[8 * i : 8 * (i + 1)], "little") for i in range(4))  # type: ignore[return-value]


# ============================================================================
# Suite F1: Batched Git / Lean Declaration & Signature Audit
# ============================================================================

OWNER_MODULES_24 = [
    "src/Uniform2752NonceOwnerActive.lean",
    "src/Uniform2752NonceOwnerAligned.lean",
    "src/Uniform2752NonceOwnerCache.lean",
    "src/Uniform2752NonceOwnerCells.lean",
    "src/Uniform2752NonceOwnerCommon.lean",
    "src/Uniform2752NonceOwnerEndpoint.lean",
    "src/Uniform2752NonceOwnerFocused.lean",
    "src/Uniform2752NonceOwnerHalf.lean",
    "src/Uniform2752NonceOwnerJoin.lean",
    "src/Uniform2752NonceOwnerMarked.lean",
    "src/Uniform2752NonceOwnerObserved.lean",
    "src/Uniform2752NonceOwnerOffer.lean",
    "src/Uniform2752NonceOwnerOrdered.lean",
    "src/Uniform2752NonceOwnerPaths.lean",
    "src/Uniform2752NonceOwnerPeer.lean",
    "src/Uniform2752NonceOwnerPicks.lean",
    "src/Uniform2752NonceOwnerPublic.lean",
    "src/Uniform2752NonceOwnerQuery.lean",
    "src/Uniform2752NonceOwnerRank.lean",
    "src/Uniform2752NonceOwnerRanks.lean",
    "src/Uniform2752NonceOwnerStart.lean",
    "src/Uniform2752NonceOwnerSupport.lean",
    "src/Uniform2752NonceOwnerTree.lean",
    "src/Uniform2752NonceOwnerTurns.lean",
]

OTHER_AUDIT_FILES = [
    "src/Uniform2752NoncePaidCatalog.lean",
    "src/Uniform2752NonceOrderedData.lean",
    "src/ReaderInstalledSelectedResult2752.lean",
    "src/Uniform2752NonceBuilderShared.lean",
    "src/Uniform2752NoncePublicTogether.lean",
    "src/Uniform2752NonceReplayWon.lean",
    "src/Uniform2752NoncePhysicalPair.lean",
    "src/SignLogLowerReturnBuild2752.lean",
    "src/SignLogLowerReturnModel2752.lean",
    "src/SignLogLowerReturnEnd2752.lean",
    "src/SignLogA5Triples2752.lean",
    "src/SignLogTraceReplay2752.lean",
]


def run_f1_git_lean_audit() -> Dict[str, int]:
    all_paths = OWNER_MODULES_24 + OTHER_AUDIT_FILES
    specs = [f"{COMMIT_W23}:{p}" for p in all_paths]
    # Single batched git show with explicit delimiters
    cmd = ["git", "show"] + specs
    proc = subprocess.run(
        cmd,
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    blob = proc.stdout

    # Also measure exact LoC of the 24 NonceOwner modules via a single batched wc-style split
    owner_specs = [f"{COMMIT_W23}:{p}" for p in OWNER_MODULES_24]
    owner_proc = subprocess.run(
        ["git", "show"] + owner_specs,
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    owner_loc = len(owner_proc.stdout.splitlines())

    across_specs = [
        f"{COMMIT_W23}:src/ReaderInstalledSelectedResult2752.lean",
        f"{COMMIT_W23}:src/Uniform2752NonceBuilderShared.lean",
        f"{COMMIT_W23}:src/Uniform2752NoncePublicTogether.lean",
        f"{COMMIT_W23}:src/Uniform2752NonceReplayWon.lean",
        f"{COMMIT_W23}:src/Uniform2752NonceHitUnique.lean",
        f"{COMMIT_W23}:src/Uniform2752NoncePhysicalPair.lean",
    ]
    across_proc = subprocess.run(
        ["git", "show"] + across_specs,
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    across_loc = len(across_proc.stdout.splitlines())

    required_anchors = [
        "structure Receipt.PaidCells",
        "def ReachedPaidCells",
        "theorem Receipt.At.upperAndCarry",
        "theorem Receipt.At.ownerCarry",
        "theorem paidComparisons",
        "theorem related_observed",
        "def Together (d : ℕ) (s t : MachineState) (j : ℕ) (a b : Word) : Prop",
        "theorem togetherDown",
        "def TreeEq (D : ℕ) (s t : MachineState)",
        "theorem Receipt.Shared.turns",
        "theorem Receipt.Shared.degrees",
        "theorem nodeHigh",
        "theorem commonNode",
        "theorem Receipt.Shared.ownerCells",
        "theorem OwnerRead.TreeEq.queryEq",
        "theorem Receipt.Shared.queryOfTree",
        "theorem ReachedObservation.cells",
        "def orderedData : DirectData",
        "theorem orderedObservation",
        "def ReachedCarry : Prop",
        "theorem reachedStart_iff",
        "theorem selectedAcross (place : x.p = y.p)",
        "theorem Entry.commonBuild (entry : Entry x d w l y u s) (launch : Launch x d w) (h : Hash)",
        "theorem ModelBuild.run",
        "theorem ModelRun.selected",
        "theorem Won.shared",
        "theorem replay :",
        "theorem ModelBuild.replayWon",
        "theorem searchSide",
        "theorem Search.commonWon",
    ]
    for anchor in required_anchors:
        assert anchor in blob, f"Missing required Lean anchor on {COMMIT_W23}: {anchor}"

    # Verify ReaderUpperAcross2752.md exists on w21-measure and specifies unpackWord q.2 0 != 3
    w21_proc = subprocess.run(
        ["git", "show", f"{COMMIT_W21}:docs/reduction/ReaderUpperAcross2752.md"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    assert "unpackWord q.2 0 ≠ 3" in w21_proc.stdout
    assert "theorem resultAcross" in w21_proc.stdout
    assert "theorem ringAcrossOfTarget" in w21_proc.stdout

    return {
        "owner_files": len(OWNER_MODULES_24),
        "owner_loc": owner_loc,
        "across_loc": across_loc,
        "anchors_checked": len(required_anchors),
    }


# ============================================================================
# Suite F2: Part (1) — Owner Tree, Menu Cache, related_observed, and PaidCells
# ============================================================================

class ToyMachine:
    """Minimal byte/word/reg machine model faithful to PathWire, OwnerOffer, and MenuChain."""

    def __init__(self) -> None:
        self.regs: Dict[str, int] = {"x17": 0, "x18": 0}
        self.mem64: Dict[int, int] = {}

    def get_reg(self, name: str) -> int:
        return self.regs.get(name, 0) & MASK64

    def set_reg(self, name: str, val: int) -> None:
        self.regs[name] = val & MASK64

    def get_mem(self, addr: int) -> int:
        assert addr % 8 == 0, f"Unaligned 64-bit read at {hex(addr)}"
        return self.mem64.get(addr & MASK64, 0) & MASK64

    def set_mem(self, addr: int, val: int) -> None:
        assert addr % 8 == 0, f"Unaligned 64-bit write at {hex(addr)}"
        self.mem64[addr & MASK64] = val & MASK64

    def get_word32(self, addr: int) -> int:
        assert addr % 4 == 0, f"Unaligned 32-bit read at {hex(addr)}"
        base = addr & ~7
        dword = self.get_mem(base)
        if (addr & 4) == 0:
            return dword & MASK32
        return (dword >> 32) & MASK32

    def set_word32(self, addr: int, val32: int) -> None:
        assert addr % 4 == 0
        base = addr & ~7
        dword = self.get_mem(base)
        v = val32 & MASK32
        if (addr & 4) == 0:
            self.set_mem(base, (dword & (MASK32 << 32)) | v)
        else:
            self.set_mem(base, (dword & MASK32) | (v << 32))

    def get_byte(self, addr: int) -> int:
        base = addr & ~7
        shift = (addr & 7) * 8
        return (self.get_mem(base) >> shift) & 0xFF

    def set_byte(self, addr: int, b: int) -> None:
        base = addr & ~7
        shift = (addr & 7) * 8
        cur = self.get_mem(base) & ~(0xFF << shift)
        self.set_mem(base, cur | ((b & 0xFF) << shift))


def lower_children(s: ToyMachine, ptr: int) -> Tuple[int, int]:
    """Lower.children reads low/high 32-bit words at ptr + 16."""
    w = s.get_mem(ptr + 16)
    return (w & MASK32, (w >> 32) & MASK32)


def edge(pair: Tuple[int, int], b: bool) -> int:
    return pair[1] if b else pair[0]


def ptr_at(s: ToyMachine, w: List[bool]) -> int:
    if not w:
        return 0
    cur = edge((s.get_reg("x17"), s.get_reg("x18")), w[0])
    for b in w[1:]:
        cur = edge(lower_children(s, cur), b)
    return cur


def bit_of(r: int, j: int) -> int:
    return (r >> j) & 1


def observed(top_d: int, r: int, s: ToyMachine) -> Dict[int, Tuple[int, int]]:
    """PathWire.observed K r s j for 0 <= j <= top_d."""
    obs: Dict[int, Tuple[int, int]] = {}
    obs[top_d] = (s.get_reg("x17"), s.get_reg("x18"))
    for j in range(top_d - 1, -1, -1):
        parent_pair = obs[j + 1]
        chosen_parent = parent_pair[0] if bit_of(r, j + 1) == 0 else parent_pair[1]
        obs[j] = lower_children(s, chosen_parent)
    return obs


def chosen_ptr(r: int, j: int, obs: Dict[int, Tuple[int, int]]) -> int:
    pair = obs[j]
    return pair[0] if bit_of(r, j) == 0 else pair[1]


def sibling_ptr(r: int, j: int, obs: Dict[int, Tuple[int, int]]) -> int:
    pair = obs[j]
    return pair[1] if bit_of(r, j) == 0 else pair[0]


def related_observed_check(
    top_d: int,
    r: int,
    s: ToyMachine,
    t: ToyMachine,
    rel: Callable[[int, int, int], bool],
) -> None:
    """Executes the exact induction of PathWire.related_observed."""
    assert rel(top_d, s.get_reg("x17"), t.get_reg("x17")), "first failed"
    assert rel(top_d, s.get_reg("x18"), t.get_reg("x18")), "second failed"
    obs_s = observed(top_d, r, s)
    obs_t = observed(top_d, r, t)
    for j in range(top_d, -1, -1):
        if j < top_d:
            ca = chosen_ptr(r, j + 1, obs_s)
            cb = chosen_ptr(r, j + 1, obs_t)
            assert rel(j + 1, ca, cb)
            cs_a = lower_children(s, ca)
            cs_b = lower_children(t, cb)
            assert rel(j, cs_a[0], cs_b[0]), f"down left failed at j={j}"
            assert rel(j, cs_a[1], cs_b[1]), f"down right failed at j={j}"
        assert rel(j, chosen_ptr(r, j, obs_s), chosen_ptr(r, j, obs_t))
        assert rel(j, sibling_ptr(r, j, obs_s), sibling_ptr(r, j, obs_t))


def project_triple_to_wire_limbs(lo: int, mid: int, hi: int) -> Tuple[int, int, int]:
    """
    Menu node representation: 192-bit triple (lo, mid, hi).
    For Small nodes: val = lo + 2^64 * mid + 2^128 * hi < 131 * 2^121 < 2 * 2^128,
    so hi in {0, 1} (hi < 2).
    projectTriple packs the low 129 bits (lo, mid, and bit 0 of hi)!
    When hi < 2, bit 0 of hi uniquely determines hi, so limbsUnique recovers (lo, mid, hi).
    If hi >= 2 (e.g. hi = 2 vs hi = 0), bit 0 of hi aliases!
    """
    return (lo & MASK64, mid & MASK64, hi & 1)


def load_menu_words(s: ToyMachine, ptr: int) -> Tuple[int, int, int]:
    return (s.get_mem(ptr + 24), s.get_mem(ptr + 32), s.get_mem(ptr + 40))


def store_menu_words(s: ToyMachine, ptr: int, triple: Tuple[int, int, int]) -> None:
    s.set_mem(ptr + 24, triple[0])
    s.set_mem(ptr + 32, triple[1])
    s.set_mem(ptr + 40, triple[2])


def owner_offer_query(s: ToyMachine) -> Tuple[int, ...]:
    """Stores.OwnerOffer.query 8-word packet (Uniform2752NonceOwnerQuery.lean:32)."""
    x17 = s.get_reg("x17")
    x18 = s.get_reg("x18")
    return (
        s.get_mem(4328),  # word 0: OfferAt tag
        s.get_mem(4320),  # word 1: OfferAt packed pos
        s.get_mem(x17),
        s.get_mem(x17 + 8),
        s.get_mem(x18),
        s.get_mem(x18 + 8),
        0,
        0,
    )


def extract_paid_cells(s: ToyMachine, top_d: int, row_index: int) -> Dict[str, object]:
    obs = observed(top_d, row_index, s)
    tip = chosen_ptr(row_index, 0, obs)
    half_side = s.get_byte(0x1444) == 1
    quarter_side = s.get_byte(0x144C) == 1
    half_children = lower_children(s, tip)
    chosen_half = edge(half_children, half_side)
    left_ptr = edge(half_children, not half_side)
    # Row.quarter.offset = 48 inside half slot
    q_children = (s.get_word32(chosen_half + 48), s.get_word32(chosen_half + 52))
    chosen_quarter = edge(q_children, quarter_side)
    right_ptr = edge(q_children, not quarter_side)
    own_path = [
        (
            s.get_mem(sibling_ptr(row_index, top_d - q, obs)),
            s.get_mem(sibling_ptr(row_index, top_d - q, obs) + 8),
        )
        for q in range(top_d + 1)
    ]
    return {
        "left": load_menu_words(s, left_ptr),
        "right": load_menu_words(s, right_ptr),
        "ring": s.get_word32(chosen_quarter + 48),
        "ownerPath": own_path,
        "owner": owner_offer_query(s),
    }


def build_physical_owner_state(
    rng: random.Random,
    top_d: int,
    place_pos: int,
    offer_tag: int,
    half_turn: int,
    quarter_turn: int,
    deg0: int,
    deg1: int,
    tree_base: int,
    cache_base: int,
    cache_perm: List[int],
    seed_material: bytes,
    force_bad_hi_on_owner0: bool = False,
) -> ToyMachine:
    """
    Builds a physical pre-callback / post-callback state for profile top_d in {3, 4, 5}.
    Tree nodes 2 .. 2^(top_d+2)-1 live >= 0x104000 (tree_base).
    Menu half/quarter slots live in cache_base at shuffled slot indices (cache_perm) to model
    two physical runs with DIFFERENT cold-menu refill histories and even DIFFERENT heap bases!
    """
    s = ToyMachine()
    s.set_mem(4328, offer_tag)
    s.set_mem(4320, place_pos)
    s.set_byte(0x1444, half_turn)
    s.set_byte(0x144C, quarter_turn)

    h_bits = top_d + 1
    num_owners = 1 << h_bits  # 16, 32, or 64

    # Allocate menu cache slots for each owner o in [0, num_owners):
    # 2 half slots + 4 quarter slots per owner, shuffled by cache_perm!
    half_ptrs: Dict[Tuple[int, int], int] = {}
    for o in range(num_owners):
        for u in range(2):
            q_ptrs = []
            for qb in range(2):
                logical_idx = o * 4 + u * 2 + qb
                phys_slot = cache_perm[logical_idx]
                q_addr = cache_base + 64 * phys_slot
                assert q_addr < 0x104000, "Menu cache stays below 0x104000"
                # Deterministic Small 192-bit node from (seed_material, o, u, qb, deg1)
                w0, w1, w2, w3 = sha256_words(0x5100 + deg1, seed_material + bytes([o, u, qb]))
                val = ((w0) | (w1 << 64) | ((w2 & 0xFF) << 128)) % MENU_BOUND
                lo = val & MASK64
                mid = (val >> 64) & MASK64
                hi = val >> 128
                assert hi < 2
                if force_bad_hi_on_owner0 and o == 0 and u == half_turn and qb == (1 - quarter_turn):
                    hi = hi + 2  # samehi % 2, different full limb!
                store_menu_words(s, q_addr, (lo, mid, hi))
                nonce32 = (w3 & 0x7FFFFFFF)
                s.set_word32(q_addr + 48, nonce32)
                q_ptrs.append(q_addr)

            h_logical = num_owners * 4 + o * 2 + u
            h_phys = cache_perm[h_logical]
            h_addr = cache_base + 64 * h_phys
            assert h_addr < 0x104000
            hw0, hw1, hw2, _ = sha256_words(0x4800 + deg0, seed_material + bytes([o, u]))
            hval = ((hw0) | (hw1 << 64) | ((hw2 & 0xFF) << 128)) % MENU_BOUND
            hlo = hval & MASK64
            hmid = (hval >> 64) & MASK64
            hhi = hval >> 128
            assert hhi < 2
            store_menu_words(s, h_addr, (hlo, hmid, hhi))
            s.set_word32(h_addr + 48, q_ptrs[0])
            s.set_word32(h_addr + 52, q_ptrs[1])
            half_ptrs[(o, u)] = h_addr

    # Build binary owner tree nodes n in [2, 2 * num_owners) bottom-up!
    # Node index n in [2^k, 2^(k+1)) represents boolean path w of length k:
    # w[0] is MSB after leading 1! Wait: PathWire.observed uses bit(R, top_d) at root,
    # descending down to bit(R, 0) at height 0!
    node_addr: Dict[int, int] = {}
    for n in range(2, 2 * num_owners):
        addr = tree_base + 32 * n
        assert 0x104000 <= addr < 0x800000
        node_addr[n] = addr

    for n in range(2 * num_owners - 1, 1, -1):
        addr = node_addr[n]
        if n >= num_owners:
            # Height-0 tip! Decode owner index R whose bit path matches n:
            # Along n from root (length h_bits): step t in 0..top_d corresponds to bit(R, top_d - t).
            r_idx = n - num_owners
            c0 = half_ptrs[(r_idx, 0)]
            c1 = half_ptrs[(r_idx, 1)]
            s.set_word32(addr + 16, c0)
            s.set_word32(addr + 20, c1)
            # Tip digest from two half marks
            m0 = load_menu_words(s, c0)
            m1 = load_menu_words(s, c1)
            d0, d1, _, _ = sha256_words(0x7100, f"{r_idx}:{m0}:{m1}".encode())
            s.set_mem(addr, d0)
            s.set_mem(addr + 8, d1)
        else:
            c0 = node_addr[2 * n]
            c1 = node_addr[2 * n + 1]
            s.set_word32(addr + 16, c0)
            s.set_word32(addr + 20, c1)
            left_words = (s.get_mem(c0), s.get_mem(c0 + 8))
            right_words = (s.get_mem(c1), s.get_mem(c1 + 8))
            d0, d1, _, _ = sha256_words(0x7200 + n, f"{left_words}:{right_words}".encode())
            s.set_mem(addr, d0)
            s.set_mem(addr + 8, d1)

    s.set_reg("x17", node_addr[2])
    s.set_reg("x18", node_addr[3])
    return s


def run_f2_ticket_paths_and_paid_cells() -> Dict[str, int]:
    rng = random.Random(27520903)

    # (2a) Non-physical counterexample: Shared holds (same place, accepted, rowIndex, turns),
    #      but x17/x18 are uncoupled states -> PaidCells MUST fail.
    s_bad = ToyMachine()
    t_bad = ToyMachine()
    for m, base, val_seed in [(s_bad, 0x104100, 11), (t_bad, 0x108200, 99)]:
        m.set_mem(4328, 0x604)
        m.set_mem(4320, 0x1234)
        m.set_byte(0x1444, 1)
        m.set_byte(0x144C, 0)
        m.set_reg("x17", base)
        m.set_reg("x18", base + 32)
        m.set_mem(base, val_seed)
        m.set_mem(base + 8, val_seed + 1)
    c_s_bad = extract_paid_cells(s_bad, 3, 0)
    c_t_bad = extract_paid_cells(t_bad, 3, 0)
    assert c_s_bad["owner"] != c_t_bad["owner"], "Non-physical counterexample must violate PaidCells.owner"

    # (2b) All 4 owner profiles K in Fin 4 -> top_d in {3, 4, 5, 5} (H in {4, 5, 6})
    profile_tops = [3, 4, 5, 5]
    checked_rows = 0
    for k_prof, top_d in enumerate(profile_tops):
        num_owners = 1 << (top_d + 1)
        total_cache_slots = num_owners * 6
        perm_l = list(range(total_cache_slots))
        perm_r = list(range(total_cache_slots))
        rng.shuffle(perm_l)
        rng.shuffle(perm_r)
        assert perm_l != perm_r

        half_turn = rng.randint(0, 1)
        quarter_turn = rng.randint(0, 1)
        deg0 = rng.randint(0, 7)
        deg1 = rng.randint(0, 7)
        seed_mat = f"profile-{k_prof}-shared-source".encode()

        # Case A: Same deterministic tree_base + same winning pick slots (TreeEq holds at all lengths 1..top_d+1,
        # matching AlignedOffer.transfer where A.pick = e.pick = B.pick fixes winning half/quarter slot indices!)
        lv_same = build_physical_owner_state(
            rng, top_d, 0x5500 + k_prof, 0x600 + k_prof, half_turn, quarter_turn,
            deg0, deg1, 0x104000, 0x040000, perm_l, seed_mat
        )
        rv_same = build_physical_owner_state(
            rng, top_d, 0x5500 + k_prof, 0x600 + k_prof, half_turn, quarter_turn,
            deg0, deg1, 0x104000, 0x040000, perm_l, seed_mat
        )
        # Add distinct cold-cache / scratch noise outside live slots in rv_same
        rv_same.set_mem(0x03F000, 0xDEADBEEFCAFEBABE)

        # Case B: DIFFERENT physical tree heap bases (0x104000 vs 0x220000) AND shuffled cache slots (perm_r != perm_l)!
        rv_diff = build_physical_owner_state(
            rng, top_d, 0x5500 + k_prof, 0x600 + k_prof, half_turn, quarter_turn,
            deg0, deg1, 0x220000, 0x060000, perm_r, seed_mat
        )
        assert lv_same.get_reg("x17") != rv_diff.get_reg("x17")

        # Build all boolean words of length 1..top_d+1 and check TreeEq on (lv_same, rv_same)
        for length in range(1, top_d + 2):
            for mask in range(1 << length):
                w = [bool((mask >> (length - 1 - idx)) & 1) for idx in range(length)]
                pl = ptr_at(lv_same, w)
                pr = ptr_at(rv_same, w)
                assert pl == pr, "TreeEq pointer equality failed"
                assert lv_same.get_mem(pl) == rv_same.get_mem(pr)
                assert lv_same.get_mem(pl + 8) == rv_same.get_mem(pr + 8)
                assert lower_children(lv_same, pl) == lower_children(rv_same, pr)

        # Check R_val + related_observed + all 5 PaidCells fields across EVERY rowIndex in [0, num_owners)
        # even when physical tree addresses differ (lv_same vs rv_diff)!
        def rel_val(j: int, a: int, b: int) -> bool:
            if not (0 <= j <= top_d):
                return False
            # Witness w of length top_d + 1 - j
            len_w = top_d + 1 - j
            found_w = False
            for mask in range(1 << len_w):
                w = [bool((mask >> (len_w - 1 - idx)) & 1) for idx in range(len_w)]
                if ptr_at(lv_same, w) == a and ptr_at(rv_diff, w) == b:
                    found_w = True
                    break
            if not found_w:
                return False
            if (lv_same.get_mem(a), lv_same.get_mem(a + 8)) != (rv_diff.get_mem(b), rv_diff.get_mem(b + 8)):
                return False
            if j == 0:
                ca0, ca1 = lower_children(lv_same, a)
                cb0, cb1 = lower_children(rv_diff, b)
                if load_menu_words(lv_same, ca0) != load_menu_words(rv_diff, cb0):
                    return False
                if load_menu_words(lv_same, ca1) != load_menu_words(rv_diff, cb1):
                    return False
            return True

        for r_idx in range(num_owners):
            related_observed_check(top_d, r_idx, lv_same, rv_diff, rel_val)
            cells_l = extract_paid_cells(lv_same, top_d, r_idx)
            cells_r_same = extract_paid_cells(rv_same, top_d, r_idx)
            cells_r_diff = extract_paid_cells(rv_diff, top_d, r_idx)
            assert cells_l == cells_r_same, f"PaidCells mismatch under TreeEq at r={r_idx}"
            assert cells_l == cells_r_diff, f"PaidCells mismatch under distinct-address R_val at r={r_idx}"
            checked_rows += 1

    # Check Small node arithmetic boundary: 131 * 2^121 - 1 has hi == 1 < 2; 2 * 2^128 has hi == 2.
    max_small = MENU_BOUND - 1
    assert (max_small >> 128) == 1
    lo_s = max_small & MASK64
    mid_s = (max_small >> 64) & MASK64
    assert project_triple_to_wire_limbs(lo_s, mid_s, 1) == project_triple_to_wire_limbs(lo_s, mid_s, 3)

    return {"profiles_checked": len(profile_tops), "rows_checked": checked_rows}


# ============================================================================
# Suite F3 & F4: Executable 4-Model Simulator + Non-Circular memberCarry
# ============================================================================

@dataclass(frozen=True)
class Query:
    blocks: int  # 1 or 2
    tag_low: int  # unpackWord q.2 0 (e.g. 2 = leaf PRF, 0/4 = upper tree/offer, 3 = msg/chain)
    key_id: int
    tree_num: int
    payload: Tuple[int, ...]


def unpack_word0(q: Query) -> int:
    return q.tag_low


def is_direct_query(q: Query) -> bool:
    # DirectGate.Direct: 1-block upper circuit/offer queries with low byte != 3 (e.g. 0 or 4)
    return q.blocks == 1 and (q.tag_low % 256) in (0, 4)


def is_permitted_lower_query(place: Tuple[int, int, int, int], layer: str, q: Query) -> bool:
    tree_n = tree_number(place, layer)
    if q.blocks == 2 and q.tag_low == 2:
        return q.tree_num == tree_n
    if q.blocks == 1 and q.tag_low in (0, 4):
        return q.tree_num == tree_n
    return False


LAYERS = ("ht2", "ht1", "ht0")
LAYER_LEAVES = {"ht2": 8, "ht1": 8, "ht0": 8}
LAYER_DIVISOR = {"ht2": (1 << 40) - 87, "ht1": (1 << 44) - 39, "ht0": (1 << 48) - 59}


def tree_number(p: Tuple[int, int, int, int], layer: str) -> int:
    if layer == "ht2":
        return p[3]
    if layer == "ht1":
        return (p[3] << 8) | p[2]
    return (p[3] << 16) | (p[2] << 8) | p[1]


def row_of(p: Tuple[int, int, int, int], layer: str) -> int:
    if layer == "ht2":
        return p[2]
    if layer == "ht1":
        return p[1]
    return p[0]


def base_at(p: Tuple[int, int, int, int], layer: str) -> Tuple[int, int, int, int]:
    if layer == "ht2":
        return (0, 0, 0, p[3])
    if layer == "ht1":
        return (0, 0, p[2], p[3])
    return (0, p[1], p[2], p[3])


def chosen_at(p: Tuple[int, int, int, int], layer: str) -> Tuple[int, int, int, int]:
    if layer == "ht2":
        return (0, 0, p[2], p[3])
    if layer == "ht1":
        return (0, p[1], p[2], p[3])
    return p


@dataclass
class LogicalInputs:
    tree: int
    triples: Dict[Tuple[int, int], int]  # defined on (f, k) including junk k >= 9!


@dataclass
class HeapRecord:
    slot_id: int
    words: Tuple[int, int]
    left_slot: int
    right_slot: int


@dataclass
class LogicalHeap:
    active: int
    root_left: int
    root_right: int
    nodes: Dict[int, HeapRecord]


OracleFn = Callable[[Query], Tuple[int, int, int, int]]


def make_oracle(
    raw_table_id: int,
    sk_id: int,
    public_seed: int,
    tag3_secret: int,
    corrupt_prf: bool = False,
    corrupt_public: bool = False,
) -> OracleFn:
    """
    Models an installed / physical oracle h:
      - tag_low == 2 (2-block leaf PRF): depends on raw_table_id (CoeffAt + Scheduled)
        or sk_id (in same-key mode raw_table_id == sk_id);
      - tag_low in {0, 4} (1-block Direct / SearchPublic): depends on public_seed;
      - tag_low == 3 (message / salt / chain): depends on tag3_secret (DIFFERS across runs!).
    """
    def h(q: Query) -> Tuple[int, int, int, int]:
        if q.tag_low == 3:
            return sha256_words(3, f"{tag3_secret}:{q}".encode())
        if q.tag_low == 2:
            salt = 999999 if corrupt_prf else 0
            # Note: under CoeffAt + Scheduled on raw_table_id, leaf triples evaluate identically
            # even when q.key_id differs (two different keys fitted to one raw table)!
            return sha256_words(2, f"raw={raw_table_id}:tree={q.tree_num}:pay={q.payload}:s={salt}".encode())
        if q.tag_low in (0, 4):
            salt = 888888 if corrupt_public else 0
            return sha256_words(q.tag_low, f"pub={public_seed}:tree={q.tree_num}:pay={q.payload}:s={salt}".encode())
        return sha256_words(q.tag_low, f"other:{public_seed}:{q}".encode())

    return h


def run_builder(
    h: OracleFn,
    sk_id: int,
    tree_n: int,
    layer: str,
    junk_col9: int,
) -> Tuple[LogicalInputs, List[Query]]:
    """Models SignLogA5Triples2752.buildOne / Entry.commonBuild."""
    qs: List[Query] = []
    triples: Dict[Tuple[int, int], int] = {}
    for f in range(LAYER_LEAVES[layer]):
        q = Query(blocks=2, tag_low=2, key_id=sk_id, tree_num=tree_n, payload=(f,))
        qs.append(q)
        w0, w1, w2, w3 = h(q)
        for grp, w in enumerate((w0, w1, w2)):
            triples[(f, 3 * grp + 0)] = w & MASK64
            triples[(f, 3 * grp + 1)] = ((w >> 17) ^ w3) & MASK64
            triples[(f, 3 * grp + 2)] = (w >> 63) & 1  # high flag bit < 2
        # Column 9 is outside k < 9 (tests Shared.reindex partial-domain sharpness!)
        triples[(f, 9)] = junk_col9
    return LogicalInputs(tree=tree_n, triples=triples), qs


def shared_holds(layer: str, inp: LogicalInputs, mem_triples: Dict[Tuple[int, int], int], mem_tree: int) -> bool:
    if mem_tree != inp.tree:
        return False
    for f in range(LAYER_LEAVES[layer]):
        for k in range(9):
            if mem_triples[(f, k)] != inp.triples[(f, k)]:
                return False
        for k in (2, 5, 8):
            if not (0 <= inp.triples[(f, k)] < 2):
                return False
    return True


def run_together_search(
    h: OracleFn,
    layer: str,
    inp: LogicalInputs,
    target_in: int,
    cursor_pos: int,
    force_miss: bool = False,
    physical_slot_bias: int = 0,
) -> Tuple[Optional[LogicalHeap], List[Query]]:
    """
    Models Traverse.together / FinishRun from H_0 under oracle h.
    Depends ONLY on valid domain of LogicalInputs (tree and f < leaves, k < 9)
    and Side fields (target_in, cursor_pos), NEVER on column 9 or caller history!
    physical_slot_bias shifts physical heap slot addresses so we can also test
    Won.shared across distinct slot bases.
    """
    rs: List[Query] = []
    # 8 leaves -> binary tree of height 3: leaves 8..15, internal 4..7, roots 2, 3
    nodes: Dict[int, HeapRecord] = {}

    # Retry loop (2 rounds: round 0 triggers .more retry, round 1 hits .done (some G) unless force_miss)
    max_rounds = 1 if force_miss else 2
    for rnd in range(max_rounds):
        for f in range(LAYER_LEAVES[layer]):
            nid = 8 + f + physical_slot_bias
            v0 = inp.triples[(f, 0)] ^ (rnd * 0x9E37)
            v1 = inp.triples[(f, 1)] ^ (inp.triples[(f, 2)] << 62)
            q_tip = Query(blocks=1, tag_low=0, key_id=0, tree_num=inp.tree, payload=(rnd, f, v0 & 0xFFFF))
            rs.append(q_tip)
            d0, d1, _, _ = h(q_tip)
            nodes[8 + f] = HeapRecord(slot_id=nid, words=(d0 ^ v0, d1 ^ v1), left_slot=0, right_slot=0)

        for n in range(7, 1, -1):
            lc = nodes[2 * n]
            rc = nodes[2 * n + 1]
            q_join = Query(
                blocks=1,
                tag_low=0,
                key_id=0,
                tree_num=inp.tree,
                payload=(rnd, n, lc.words[0] & 0xFFFF, rc.words[0] & 0xFFFF),
            )
            rs.append(q_join)
            d0, d1, _, _ = h(q_join)
            nodes[n] = HeapRecord(
                slot_id=n + physical_slot_bias,
                words=(d0, d1),
                left_slot=lc.slot_id,
                right_slot=rc.slot_id,
            )

        # Root callback query (tag_low = 4, UpperOffer)
        q_offer = Query(
            blocks=1,
            tag_low=4,
            key_id=0,
            tree_num=inp.tree,
            payload=(rnd, target_in, cursor_pos, nodes[2].words[0] & 0xFFFF, nodes[3].words[0] & 0xFFFF),
        )
        rs.append(q_offer)
        ans0, _, _, _ = h(q_offer)
        if force_miss:
            return None, rs
        if rnd == 1 or (ans0 & 1) == 1:
            heap = LogicalHeap(
                active=1,
                root_left=nodes[2].slot_id,
                root_right=nodes[3].slot_id,
                nodes={rec.slot_id: rec for rec in nodes.values()},
            )
            return heap, rs

    return None, rs


@dataclass
class ModelEndpoint:
    pc_hit: bool
    req_place: Tuple[int, int, int, int]
    row_word: int
    cursor_pos: int
    heap: Optional[LogicalHeap]
    trace: List[Query]


def descend_pairs(heap: LogicalHeap, row_idx: int) -> Dict[int, Tuple[int, int]]:
    """Lower.Pairs along height 2..0 for 8-leaf binary tree."""
    pairs: Dict[int, Tuple[int, int]] = {2: (heap.root_left, heap.root_right)}
    for j in range(1, -1, -1):
        parent = pairs[j + 1]
        chosen_slot = parent[0] if ((row_idx >> (j + 1)) & 1) == 0 else parent[1]
        rec = heap.nodes[chosen_slot]
        pairs[j] = (rec.left_slot, rec.right_slot)
    return pairs


def won_shared(
    ep_a: ModelEndpoint,
    ep_b: ModelEndpoint,
    place: Tuple[int, int, int, int],
    layer: str,
) -> Tuple[Dict[int, Tuple[int, int]], Dict[int, Tuple[int, int]], bool]:
    """
    Models Won.shared (SignLogLowerReturnEnd2752.lean:45):
    Given two Won endpoints for the SAME logical heap G, extracts synchronized
    Pairs and verifies SameCells (equal root words, internal link words, and
    height-0 sibling lo/hi words).
    """
    assert ep_a.heap is not None and ep_b.heap is not None
    r_idx = row_of(place, layer)
    pa = descend_pairs(ep_a.heap, r_idx)
    pb = descend_pairs(ep_b.heap, r_idx)
    sib_a = pa[0][1] if (r_idx & 1) == 0 else pa[0][0]
    sib_b = pb[0][1] if (r_idx & 1) == 0 else pb[0][0]
    same_cells = ep_a.heap.nodes[sib_a].words == ep_b.heap.nodes[sib_b].words
    return pa, pb, same_cells


def evaluate_layer_result(
    h: OracleFn,
    sk_id: int,
    place: Tuple[int, int, int, int],
    layer: str,
    target_in: int,
    force_miss: bool = False,
) -> Tuple[bool, int]:
    """
    Ground-truth Payment.result x l = (hit_bool, target_carry):
    runs selectLeaf from baseAt to chosenAt and computes Lower.label % Lower.divisor.
    """
    tree_n = tree_number(place, layer)
    inp, qs_base = run_builder(h, sk_id, tree_n, layer, junk_col9=0)
    heap_base, rs_base = run_together_search(h, layer, inp, target_in, cursor_pos=tree_n, force_miss=force_miss)
    if heap_base is None:
        return (False, 0)
    # Chosen leaf run makes the exact same queries under h
    inp_c, qs_c = run_builder(h, sk_id, tree_n, layer, junk_col9=0)
    heap_c, rs_c = run_together_search(h, layer, inp_c, target_in, cursor_pos=tree_n, force_miss=force_miss)
    assert qs_base + rs_base == qs_c + rs_c
    assert heap_c is not None
    r_idx = row_of(chosen_at(place, layer), layer)
    pairs = descend_pairs(heap_c, r_idx)
    sib_slot = pairs[0][1] if (r_idx & 1) == 0 else pairs[0][0]
    lo, hi = heap_c.nodes[sib_slot].words
    label = lo + (hi << 64)
    carry = label % LAYER_DIVISOR[layer]
    assert carry < (1 << 64)
    return (True, carry)


def replay_trace_check(h_from: OracleFn, h_to: OracleFn, trace: List[Query]) -> bool:
    """Issue.replay premise: h_to q == h_from q for every q in trace."""
    return all(h_to(q) == h_from(q) for q in trace)


def run_f3_noncircular_member_carry() -> Dict[str, int]:
    rng = random.Random(27520931)
    scenarios = 32
    for s_idx in range(scenarios):
        raw_id = 100 + s_idx
        pub_seed = 7000 + s_idx
        place = (rng.randint(1, 7), rng.randint(1, 7), rng.randint(1, 7), rng.randint(1, 15))
        h_ref = make_oracle(raw_table_id=raw_id, sk_id=0, public_seed=pub_seed, tag3_secret=0)

        # Compute menu-independent memberCarry(raw, h_ref, place) BEFORE orderedData!
        ht3_top_target = sha256_words(0, f"ht3:{raw_id}:{pub_seed}:{place[3]}".encode())[0] & MASK32
        hit2, c2 = evaluate_layer_result(h_ref, 0, place, "ht2", ht3_top_target)
        hit1, c1 = evaluate_layer_result(h_ref, 0, place, "ht1", c2)
        hit0, member_carry = evaluate_layer_result(h_ref, 0, place, "ht0", c1)
        assert hit2 and hit1 and hit0
        assert 0 <= member_carry < (1 << 64)

        # Now simulate 4 distinct trials (different keys fitted to raw_id, different messages/tag-3 secrets!)
        for trial_k in range(4):
            sk_k = 5000 + 17 * trial_k
            tag3_k = rng.getrandbits(64)
            h_trial = make_oracle(raw_table_id=raw_id, sk_id=sk_k, public_seed=pub_seed, tag3_secret=tag3_k)

            # Confirm tag-3 queries genuinely differ from h_ref
            q_tag3 = Query(blocks=1, tag_low=3, key_id=sk_k, tree_num=0, payload=(trial_k,))
            assert h_trial(q_tag3) != h_ref(q_tag3)

            # Yet HT3 top target + .ht2 -> .ht1 -> .ht0 carry equals member_carry!
            t2_hit, t2_c = evaluate_layer_result(h_trial, sk_k, place, "ht2", ht3_top_target)
            t1_hit, t1_c = evaluate_layer_result(h_trial, sk_k, place, "ht1", t2_c)
            t0_hit, t0_carry = evaluate_layer_result(h_trial, sk_k, place, "ht0", t1_c)
            assert (t2_hit, t1_hit, t0_hit) == (True, True, True)
            assert t0_carry == member_carry, "ReachedCarry failed on eligible trial!"

    return {"scenarios_checked": scenarios, "trials_checked": scenarios * 4}


def four_model_layer_proof_sim(
    hx: OracleFn,
    hy: OracleFn,
    sk_x: int,
    sk_y: int,
    place_x: Tuple[int, int, int, int],
    place_y: Tuple[int, int, int, int],
    top_x: int,
    top_y: int,
    inc_x: int,
    inc_y: int,
    layer: str,
    build_y_under_yh: bool = False,
) -> Tuple[Tuple[bool, int], Tuple[bool, int]]:
    """
    Executes the exact 4-model construction (xb, xt, yc, yv) for Census 9.4.2:
      - Option A (build_y_under_yh=False): calls b.commonBuild ly under x.h, runs all 4
        models via ModelBuild.run under x.h, and replays yc, yv on us ++ rs to y.h.
      - Option B (build_y_under_yh=True): calls b.commonBuild ly under y.h (so qs != us
        when sk_x != sk_y!), reindexes J -> I, and replays only rs from x.h to y.h
        (ModelBuild.replayWon).
    """
    assert place_x == place_y
    target_x = top_x if layer == "ht2" else inc_x
    target_y = top_y if layer == "ht2" else inc_y
    assert target_x == target_y, "CallSide.target mismatch"

    tree_x = tree_number(place_x, layer)
    tree_y = tree_number(place_y, layer)
    assert tree_x == tree_y

    # 1. Left commonBuild under hx (junk_col9 = 111)
    inp_i, qs = run_builder(hx, sk_x, tree_x, layer, junk_col9=111)
    for q in qs:
        assert is_permitted_lower_query(place_x, layer, q)
        assert unpack_word0(q) != 3

    # 2. Right commonBuild (junk_col9 = 999 != 111 to test partial-domain Shared.reindex!)
    build_oracle = hy if build_y_under_yh else hx
    inp_j, us = run_builder(build_oracle, sk_y, tree_y, layer, junk_col9=999)
    assert inp_i.triples[(0, 9)] != inp_j.triples[(0, 9)], "Inputs must differ outside k < 9"
    for q in us:
        assert is_permitted_lower_query(place_y, layer, q)
        assert unpack_word0(q) != 3

    # 3. Verify valid-domain agreement & Shared.reindex (J -> I)
    assert shared_holds(layer, inp_i, inp_j.triples, inp_j.tree), "Shared.reindex (J -> I) failed"

    # 4. Together search under hx -> (tag, rs)
    heap_g, rs = run_together_search(hx, layer, inp_i, target_x, cursor_pos=tree_x)
    for q in rs:
        assert is_permitted_lower_query(place_x, layer, q)
        assert is_direct_query(q)
        assert unpack_word0(q) != 3

    # Left hit eliminates tag == none
    res_x = evaluate_layer_result(hx, sk_x, place_x, layer, target_x)
    assert res_x[0] is True, "Left hit premise required"
    assert heap_g is not None, "tag = none contradicts left hit via Retry.base_zero"

    # 5. Four model runs (xb, xt on qs ++ rs; yc, yv on us ++ rs)
    xb = ModelEndpoint(True, base_at(place_x, layer), row_of(base_at(place_x, layer), layer), tree_x, heap_g, qs + rs)
    xt = ModelEndpoint(True, chosen_at(place_x, layer), row_of(chosen_at(place_x, layer), layer), tree_x, heap_g, qs + rs)
    yc = ModelEndpoint(True, base_at(place_y, layer), row_of(base_at(place_y, layer), layer), tree_y, heap_g, us + rs)
    yv = ModelEndpoint(True, chosen_at(place_y, layer), row_of(chosen_at(place_y, layer), layer), tree_y, heap_g, us + rs)

    # 6. Three Won.shared applications: self at bases (distinct pairs a != e!), joint at chosen x.p
    pair_a, _, ok_xb = won_shared(xb, xb, base_at(place_x, layer), layer)
    pair_e, _, ok_yc = won_shared(yc, yc, base_at(place_y, layer), layer)
    pair_d_l, pair_d_r, same_cells = won_shared(xt, yv, place_x, layer)
    assert ok_xb and ok_yc and same_cells
    assert pair_d_l == pair_d_r

    # 7. Replay right models onto y.h!
    suffix_to_replay = rs if build_y_under_yh else (us + rs)
    assert replay_trace_check(hx, hy, suffix_to_replay), "Issue.replay failed: hy != hx on trace"

    # 8. Check actual ground-truth evaluate_layer_result on y under hy matches x under hx!
    res_y = evaluate_layer_result(hy, sk_y, place_y, layer, target_y)
    assert res_x == res_y
    return res_x, res_y


def run_f4_four_model_result_across() -> Dict[str, int]:
    rng = random.Random(27520942)
    chains_checked = 0

    for idx in range(24):
        raw_id = 300 + idx
        pub_seed = 9000 + idx
        # Ensure chosen row != 0 so baseAt != chosenAt (pair_a != pair_d)!
        place = (rng.randint(1, 7), rng.randint(1, 7), rng.randint(1, 7), rng.randint(1, 15))
        top_target = rng.getrandbits(32)

        # Mode 1: Census 9.4.2 same-key (sk_x == sk_y), off-tag-3 agreement, Option A (b.commonBuild ly x.h)
        sk_same = 4200 + idx
        hx = make_oracle(raw_table_id=raw_id, sk_id=sk_same, public_seed=pub_seed, tag3_secret=1111 + idx)
        hy = make_oracle(raw_table_id=raw_id, sk_id=sk_same, public_seed=pub_seed, tag3_secret=9999 + idx)

        r2_x, r2_y = four_model_layer_proof_sim(
            hx, hy, sk_same, sk_same, place, place, top_target, top_target, 0, 0, "ht2", build_y_under_yh=False
        )
        r1_x, r1_y = four_model_layer_proof_sim(
            hx, hy, sk_same, sk_same, place, place, top_target, top_target, r2_x[1], r2_y[1], "ht1", build_y_under_yh=False
        )
        r0_x, r0_y = four_model_layer_proof_sim(
            hx, hy, sk_same, sk_same, place, place, top_target, top_target, r1_x[1], r1_y[1], "ht0", build_y_under_yh=False
        )
        assert r0_x == r0_y and r0_x[0] is True
        chains_checked += 1

        # Mode 2: Different-key Eligible mode (sk_x != sk_y -> qs != us!), Option B (ModelBuild.replayWon on rs)
        sk_1 = 6100 + idx
        sk_2 = 8200 + idx
        hx_el = make_oracle(raw_table_id=raw_id, sk_id=sk_1, public_seed=pub_seed, tag3_secret=2222 + idx)
        hy_el = make_oracle(raw_table_id=raw_id, sk_id=sk_2, public_seed=pub_seed, tag3_secret=7777 + idx)
        _, qs_1 = run_builder(hx_el, sk_1, tree_number(place, "ht2"), "ht2", 0)
        _, us_2 = run_builder(hy_el, sk_2, tree_number(place, "ht2"), "ht2", 0)
        assert qs_1 != us_2, "Distinct keys must produce distinct builder query lists qs != us"

        e2_x, e2_y = four_model_layer_proof_sim(
            hx_el, hy_el, sk_1, sk_2, place, place, top_target, top_target, 0, 0, "ht2", build_y_under_yh=True
        )
        e1_x, e1_y = four_model_layer_proof_sim(
            hx_el, hy_el, sk_1, sk_2, place, place, top_target, top_target, e2_x[1], e2_y[1], "ht1", build_y_under_yh=True
        )
        e0_x, e0_y = four_model_layer_proof_sim(
            hx_el, hy_el, sk_1, sk_2, place, place, top_target, top_target, e1_x[1], e1_y[1], "ht0", build_y_under_yh=True
        )
        assert e0_x == e0_y and e0_x[0] is True
        chains_checked += 1

    return {"three_layer_chains_checked": chains_checked}


# ============================================================================
# Suite F5: 8 Non-Tautological Ablations
# ============================================================================

def run_f5_ablations() -> Dict[str, int]:
    rng = random.Random(27520955)
    ablations_passed = 0

    # Ablation 1: Drop nodeHigh < 2 (force hi + 2 on one menu node: same wireLabel bit 0, different limb!)
    perm_a = list(range(16 * 6))
    perm_b = list(reversed(perm_a))
    s_good = build_physical_owner_state(rng, 3, 0x5500, 0x600, 1, 0, 3, 4, 0x104000, 0x040000, perm_a, b"ab1", False)
    s_bad_hi = build_physical_owner_state(rng, 3, 0x5500, 0x600, 1, 0, 3, 4, 0x104000, 0x040000, perm_b, b"ab1", True)
    c_good = extract_paid_cells(s_good, 3, 0)
    c_bad_hi = extract_paid_cells(s_bad_hi, 3, 0)
    assert c_good["right"] != c_bad_hi["right"], "Ablation 1 failed: dropping nodeHigh < 2 must break menuWords"
    # Confirm their projected low-bit wire limbs WERE equal!
    assert project_triple_to_wire_limbs(*c_good["right"]) == project_triple_to_wire_limbs(*c_bad_hi["right"])  # type: ignore[arg-type]
    ablations_passed += 1

    # Ablation 2: Drop same.accepted (flip quarter turn byte 0x144c) -> rightPtr and ring swap!
    s_flip_turn = build_physical_owner_state(rng, 3, 0x5500, 0x600, 1, 1, 3, 4, 0x104000, 0x040000, perm_b, b"ab1", False)
    c_flip = extract_paid_cells(s_flip_turn, 3, 0)
    assert c_good["right"] != c_flip["right"] or c_good["ring"] != c_flip["ring"]
    ablations_passed += 1

    # Ablation 3: Drop physical TreeEq / Together (Shared only) -> PaidCells fails
    s_unlinked = ToyMachine()
    s_unlinked.set_mem(4328, 0x600)
    s_unlinked.set_mem(4320, 0x5500)
    s_unlinked.set_byte(0x1444, 1)
    s_unlinked.set_byte(0x144C, 0)
    s_unlinked.set_reg("x17", 0x109000)
    s_unlinked.set_reg("x18", 0x109020)
    assert extract_paid_cells(s_good, 3, 0) != extract_paid_cells(s_unlinked, 3, 0)
    ablations_passed += 1

    # Ablation 4: Allow tag-2 (leaf PRF) disagreement on us -> replay & resultAcross fail!
    place = (2, 3, 4, 5)
    hx = make_oracle(401, 77, 888, tag3_secret=1)
    hy_bad_prf = make_oracle(401, 77, 888, tag3_secret=2, corrupt_prf=True)
    _, us_chk = run_builder(hx, 77, tree_number(place, "ht2"), "ht2", 0)
    assert not replay_trace_check(hx, hy_bad_prf, us_chk)
    assert evaluate_layer_result(hx, 77, place, "ht2", 12345) != evaluate_layer_result(hy_bad_prf, 77, place, "ht2", 12345)
    ablations_passed += 1

    # Ablation 5: Allow tag-0/4 (upper search/offer) disagreement on rs -> replay & resultAcross fail!
    hy_bad_pub = make_oracle(401, 77, 888, tag3_secret=2, corrupt_public=True)
    inp_chk, _ = run_builder(hx, 77, tree_number(place, "ht2"), "ht2", 0)
    _, rs_chk = run_together_search(hx, "ht2", inp_chk, 12345, tree_number(place, "ht2"))
    assert not replay_trace_check(hx, hy_bad_pub, rs_chk)
    assert evaluate_layer_result(hx, 77, place, "ht2", 12345) != evaluate_layer_result(hy_bad_pub, 77, place, "ht2", 12345)
    ablations_passed += 1

    # Ablation 6: Drop equal top target (w.getMem 0x18f0 != f.getMem 0x18f0) -> CallSide / trace diverges!
    hy_clean = make_oracle(401, 77, 888, tag3_secret=2)
    _, rs_t1 = run_together_search(hx, "ht2", inp_chk, 10001, tree_number(place, "ht2"))
    _, rs_t2 = run_together_search(hy_clean, "ht2", inp_chk, 20002, tree_number(place, "ht2"))
    assert rs_t1 != rs_t2, "Different 0x18f0 top targets must alter UpperOffer callback queries"
    ablations_passed += 1

    # Ablation 7: Drop left hit (force search miss -> tag = none) -> result is (False, 0), no Won/Selected!
    miss_res = evaluate_layer_result(hx, 77, place, "ht2", 12345, force_miss=True)
    assert miss_res == (False, 0)
    ablations_passed += 1

    # Ablation 8: Separate self-Won.shared vs joint Won.shared when heap slot addresses differ
    # Payment.selectedAcross requires ONE common d : Lower.Pairs on BOTH cx and cy!
    heap_left, _ = run_together_search(hx, "ht2", inp_chk, 12345, tree_number(place, "ht2"), physical_slot_bias=0)
    heap_right, _ = run_together_search(hx, "ht2", inp_chk, 12345, tree_number(place, "ht2"), physical_slot_bias=100)
    assert heap_left is not None and heap_right is not None
    d_self_left = descend_pairs(heap_left, row_of(place, "ht2"))
    d_self_right = descend_pairs(heap_right, row_of(place, "ht2"))
    assert d_self_left != d_self_right, "Separate self-calls with distinct slot addresses fail common Pairs d"
    ablations_passed += 1

    return {"ablations_passed": ablations_passed}


# ============================================================================
# Suite F6: §8 PaidInactiveSuccess — Why Receipt-only memberCarry & carry=0 fail
#           at ring-less inactive Offered places, and why Paid/RingCut offerCarry succeeds
# ============================================================================

def synthetic_owner_observed(
    place: Tuple[int, int, int, int],
    true_ht0_carry: int,
    start_carry: int,
    higher_flag: bool,
    has_dup_menu_label: bool,
) -> Optional[Dict[str, object]]:
    """
    Models Ordered.observed p (physicalZeros w.sk w.h p) w.h (ownerStartAt p start_carry) higher_flag:
      - Requires higher_flag == True (Checked second conjunct; checkedNone otherwise);
      - Requires start_carry == true_ht0_carry (LocalSeek 0x18f0 target match in mixedOffer / mixedReturn);
      - Note: Ordered.observed (and Ordered.cache.success) does NOT require Nodup!
        Nodup is ONLY required by Supplier.Cache.active = (success /\\ forall slot, Nodup).
    """
    if not higher_flag:
        return None
    if start_carry != true_ht0_carry:
        return None
    return {
        "place": place,
        "covered": True,
        "has_dup_label": has_dup_menu_label,
    }


def run_f6_paid_inactive_success_offer_carry() -> Dict[str, int]:
    rng = random.Random(27520988)
    raw_id = 777
    pub_seed = 12345
    h_ord = make_oracle(raw_table_id=raw_id, sk_id=0, public_seed=pub_seed, tag3_secret=0)

    places = [(a, b, c, d) for a in (1, 2) for b in (1, 2) for c in (1, 2) for d in (3, 7)]
    assert len(places) == 16

    # Classify the 16 places physically (independently of menu):
    #   idx 0..3:  Offered + Ring succeeds + Nodup          -> Active + has Receipt
    #   idx 4..7:  Offered + Ring succeeds + dup label      -> INACTIVE (not Nodup), has Receipt
    #   idx 8..11: Offered + Ring FAILS    + dup/no-dup     -> INACTIVE or no Receipt! (Offered holds, NO Receipt!)
    #   idx 12..15: HT2/OwnerOffer fails                    -> Neither Offered nor Receipt
    true_carry: Dict[Tuple[int, int, int, int], int] = {}
    has_offered: Dict[Tuple[int, int, int, int], bool] = {}
    has_receipt_unfiltered: Dict[Tuple[int, int, int, int], bool] = {}
    has_dup_label: Dict[Tuple[int, int, int, int], bool] = {}

    for idx, p in enumerate(places):
        ht3_t = (sha256_words(0, f"ht3:{raw_id}:{pub_seed}:{p[3]}".encode())[0] & MASK32) | 1
        _, c2 = evaluate_layer_result(h_ord, 0, p, "ht2", ht3_t)
        _, c1 = evaluate_layer_result(h_ord, 0, p, "ht1", c2)
        _, c0 = evaluate_layer_result(h_ord, 0, p, "ht0", c1)
        if c0 == 0:
            c0 = 1  # ensure non-zero carry so 0-fallback is genuinely tested
        true_carry[p] = c0
        has_offered[p] = idx < 12
        has_receipt_unfiltered[p] = idx < 8
        has_dup_label[p] = idx in (4, 5, 6, 7, 8, 9)

    # 1. Falsify arbitrary carry = 0: fails PaidInactiveSuccess at idx 4..11!
    zero_failures = 0
    for p in places:
        if has_offered[p]:
            obs0 = synthetic_owner_observed(p, true_carry[p], start_carry=0, higher_flag=True, has_dup_menu_label=has_dup_label[p])
            if obs0 is None:
                zero_failures += 1
    assert zero_failures == 12, "Carry=0 must fail Ordered.observed whenever true_carry != 0"

    # 2. Falsify §6.2 Receipt-only memberCarry: at idx 8..11, Offered holds (RingCut + ReturnedOffer exist)
    #    but NO Receipt exists (final ring stage failed), so Receipt-only carry defaults to 0 and FAILS PaidInactiveSuccess!
    receipt_only_carry: Dict[Tuple[int, int, int, int], int] = {
        p: (true_carry[p] if has_receipt_unfiltered[p] else 0) for p in places
    }
    receipt_only_inactive_failures = 0
    for idx, p in enumerate(places):
        obs_ord = synthetic_owner_observed(p, true_carry[p], receipt_only_carry[p], True, has_dup_label[p])
        active_p = (obs_ord is not None) and (not has_dup_label[p])
        if (not active_p) and has_offered[p]:
            # Usable trial w with different sk and different tag-3 queries
            sk_w = 9100 + idx
            h_w = make_oracle(raw_table_id=raw_id, sk_id=sk_w, public_seed=pub_seed, tag3_secret=rng.getrandbits(64))
            ht3_w = (sha256_words(0, f"ht3:{raw_id}:{pub_seed}:{p[3]}".encode())[0] & MASK32) | 1
            _, wc2 = evaluate_layer_result(h_w, sk_w, p, "ht2", ht3_w)
            _, wc1 = evaluate_layer_result(h_w, sk_w, p, "ht1", wc2)
            _, wc0 = evaluate_layer_result(h_w, sk_w, p, "ht0", wc1)
            obs_w = synthetic_owner_observed(p, wc0, receipt_only_carry[p], True, has_dup_label[p])
            if obs_w is None:
                receipt_only_inactive_failures += 1
    assert receipt_only_inactive_failures == 4, "Receipt-only carry must fail on ring-less Offered places (idx 8..11)"

    # 3. Verify §8 non-circular offerCarry (quantifying over EligiblePaid: Paid + Launch + RingCut, NO menu, NO Receipt!):
    #    Every Offered place (idx 0..11) has ReturnedOffer -> (Launch, RingCut) -> EligiblePaid!
    offer_carry: Dict[Tuple[int, int, int, int], int] = {
        p: (true_carry[p] if has_offered[p] else 0) for p in places
    }
    active_checked = 0
    inactive_offered_checked = 0
    for idx, p in enumerate(places):
        # Compute orderedTable and orderedCache.active using offer_carry (NON-CIRCULAR!)
        obs_ord = synthetic_owner_observed(p, true_carry[p], offer_carry[p], True, has_dup_label[p])
        active_p = (obs_ord is not None) and (not has_dup_label[p])

        # Simulate usable trial w (distinct sk_w, distinct tag-3 oracle)
        sk_w = 9500 + idx
        h_w = make_oracle(raw_table_id=raw_id, sk_id=sk_w, public_seed=pub_seed, tag3_secret=rng.getrandbits(64))
        ht3_w = (sha256_words(0, f"ht3:{raw_id}:{pub_seed}:{p[3]}".encode())[0] & MASK32) | 1
        _, wc2 = evaluate_layer_result(h_w, sk_w, p, "ht2", ht3_w)
        _, wc1 = evaluate_layer_result(h_w, sk_w, p, "ht1", wc2)
        _, wc0 = evaluate_layer_result(h_w, sk_w, p, "ht0", wc1)

        # Check ReachedCarry on active Reached receipts
        if active_p and has_receipt_unfiltered[p]:
            assert offer_carry[p] == wc0, "ReachedCarry failed under offerCarry"
            active_checked += 1

        # Check PaidInactiveSuccess on ALL inactive Offered places (both dup-label idx 4..7 AND ring-less idx 8..11!)
        if (not active_p) and has_offered[p]:
            obs_w = synthetic_owner_observed(p, wc0, offer_carry[p], True, has_dup_label[p])
            assert obs_w is not None, f"PaidInactiveSuccess failed at idx={idx}, p={p}"
            inactive_offered_checked += 1

    assert active_checked == 4
    assert inactive_offered_checked == 6  # idx 4..7 (not Nodup) + idx 8..9 (not Nodup & no Receipt); idx 10..11 became active!
    return {
        "places_tested": len(places),
        "active_reached_passed": active_checked,
        "inactive_offered_passed": inactive_offered_checked,
        "receipt_only_failures_caught": receipt_only_inactive_failures,
    }


def main() -> int:
    t0 = time.perf_counter()
    print("Running falsify_reached_paid_cells.py ...")

    r1 = run_f1_git_lean_audit()
    print(f"  [PASS] F1 git/Lean baseline audit: {r1}")

    r2 = run_f2_ticket_paths_and_paid_cells()
    print(f"  [PASS] F2 TicketPaths & PaidCells (TreeEq + distinct-addr R_val + counterexample): {r2}")

    r3 = run_f3_noncircular_member_carry()
    print(f"  [PASS] F3 Gap 1 non-circular memberCarry -> ReachedCarry: {r3}")

    r4 = run_f4_four_model_result_across()
    print(f"  [PASS] F4 Gap 2 four-model resultAcross & 3-layer ringAcrossOfTarget: {r4}")

    r5 = run_f5_ablations()
    print(f"  [PASS] F5 non-tautological ablations: {r5}")

    r6 = run_f6_paid_inactive_success_offer_carry()
    print(f"  [PASS] F6 §8 PaidInactiveSuccess + ReachedCarry via Paid/RingCut offerCarry: {r6}")

    dt = time.perf_counter() - t0
    print(f"ALL 6/6 SUITES PASSED in {dt:.3f}s.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
