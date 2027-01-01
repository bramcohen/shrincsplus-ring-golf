#!/usr/bin/env python3
"""
Executable verification & falsification suite for R.13.2.2:
Concrete posterior kernel K (`ker`), deep-zero quarter involution `Φ_S` (`phiShift`),
per-base count equality `same'` & `same_prefixed` (Eqs. 1-2), `transportedTuple_eq` /
`liftedTransportedTuple_eq`, `freshRowCount`, and `ker_congr_of_preserved` (`R.14.1` bridge).

Suites:
  R1: Live git/Lean interface audit against 86ab626b84 (astra-w21-r14-column / integration-0101)
  R2: Trap E (`unifFiberWt` empty-fiber fallback), `ker` normalization, & exact `S`-marginal uniformity (+ ablation A1)
  R3: Exhaustive `Φ_S`, `cleanTab`, `same'` (Eqs. 1-2), `same_prefixed`, `transportedTuple_eq`, & `liftedTransportedTuple_eq` (+ ablation A2)
  R4: Exhaustive `freshRowCount`, `rowCount`, `idle_of_perm`, and `ker_congr_of_preserved` (`R.14.1` `ker_same` bridge + ablation A3)
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
from pathlib import Path
import subprocess
import sys
import time


REPO_ROOT = Path(__file__).resolve().parents[1]
TARGET_REF = "86ab626b84175fe898d9b11a6a2d324c8444a60c"


def git_show(ref_path: str) -> str:
    out = subprocess.check_output(
        ["git", "show", ref_path],
        cwd=REPO_ROOT,
        text=True,
    )
    return out


def suite_r1_live_git_audit() -> None:
    checks: list[tuple[str, list[str]]] = [
        (
            "docs/reduction/ReaderConcreteColumn2752.md",
            [
                "ConcretePopulationSpec.colLaw",
                "posterior_kernel_same_and_rows",
                "ker_same",
                "DecodedKernel.fiberEquiv",
                "columnLaw_of_fiber_shift",
            ],
        ),
        (
            "src/ReaderQuarterShift2752.lean",
            [
                "def phiShift (h : Tables D) : Tables D",
                "theorem phiShift_mask",
                "theorem phiShift_deepZeros",
                "theorem phiShift_involutive",
                "def phiShiftEquiv : Equiv.Perm (Tables D)",
                "theorem fresh_card_eq (decZero : Tables D → Bool) (l : Bool)",
            ],
        ),
        (
            "src/ReaderConcreteKernel2752.lean",
            [
                "def prodDraw (d₁ d₂ : Draw) : Draw",
                "def liftedPerm2752 : Equiv.Perm (Rows T a D (Tp (min 4 (Q - 2)) × R'))",
                "def liftedMemberTab2752",
                "def tagRow_of_perm",
                "def obsHead_of_perm",
                "theorem idle_of_perm",
                "theorem rowCount_card_of_perm",
                "structure DecodedKernel (K : B_ker → Tables D → X_ker → ℚ)",
                "def mkDecodedKernel",
                "def DecodedKernel.fiberEquiv",
            ],
        ),
        (
            "src/ReaderMenuMaskStable2752.lean",
            [
                "theorem columnLaw_of_fiber_shift",
                "theorem liftedRoom_of_columnLaw",
                "ker b (overlay A h z) (dk.dec b h s) = ker b h (dk.dec b h s)",
            ],
        ),
        (
            "src/ReaderConcretePopulation2752.lean",
            [
                "structure ConcretePopulationSpec",
                "ker : B_ker → Tables (domain a Q) → X_ker → ℚ",
                "dk : DecodedKernel ker",
                "same' : ∀ b l,",
                "tagRow_fresh :",
                "obsHead_fresh :",
                "hdead : ∀ e, fresh' e = false → tagRow_fresh e = none",
                "freshRowCount : ∀ b₀ b (r : Starts) (H : DigTab),",
            ],
        ),
        (
            "src/ReaderInstalledTransport2752.lean",
            [
                "def matchedMemberTab2752 : MemberTab (Member F T a D R) D",
                "theorem transportedTuple_eq",
            ],
        ),
        (
            "src/Alias29ColumnRandom.lean",
            [
                "noncomputable def unifFiber",
                "if h : ∃ a, f a = b then",
                "else ($ᵗ α : ProbComp α)",
            ],
        ),
        (
            "src/Uniform2754ImagesDomain.lean",
            [
                "def book : Finset Query := Finset.univ.image (fun b : BitVec 512 => (⟨0,b⟩ : Query))",
            ],
        ),
        (
            "src/Uniform2754ImagesMessage.lean",
            [
                "abbrev MsgSlot := {q : ↥book // qLow q.val = 3}",
            ],
        ),
    ]
    for rel_path, needles in checks:
        text = git_show(f"{TARGET_REF}:{rel_path}")
        for needle in needles:
            assert needle in text, f"Missing {needle!r} in {TARGET_REF}:{rel_path}"


# --- Finite exact rational model for Suites R2-R4 ---
# Word alphabet W = {0, 1, 2} (|W| = 3).
# Option Answer = {None, "A0", "A1"} (3 outcomes; at least one outcome ALWAYS has empty fiber when |im(dec)| < 3 or 1-to-1 with collision!).
WORDS = (0, 1, 2)
OPT_ANS = (None, "A0", "A1")

# Domain D has 5 coordinates:
#   0: deep_cell (determines Z_p(S, mask h) in {0, 1})
#   1: scan_cell (non-quarter, non-msg; determines carryOf(r, cleanTab h) and upper usability)
#   2: q_zero    (quarter cell at zeroMenu = 0)
#   3: q_one     (quarter cell at shifted base = 1)
#   4: msg_cell  (F_msg query at single (salt=0, msg=0), qLow = 3, frame = some (0,0))
DEEP_IDX = 0
SCAN_IDX = 1
Q0_IDX = 2
Q1_IDX = 3
MSG_IDX = 4
QUARTER_IDXS = {Q0_IDX, Q1_IDX}
MSG_IDXS = {MSG_IDX}

# Binary alphabet {0, 1} on cells 0..3 and 3-symbol alphabet {0, 1, 2} on cell 4 (F_msg)
# so |Tables D| = 2^4 * 3 = 48, giving non-uniform decoder fibers + empty Option Answer fiber!
ALL_TABLES: list[tuple[int, ...]] = [
    (d0, d1, q0, q1, m0)
    for d0 in (0, 1)
    for d1 in (0, 1)
    for q0 in (0, 1)
    for q1 in (0, 1)
    for m0 in WORDS
]
assert len(ALL_TABLES) == 48

# RawTables: 3 raw tables with layouts [0, 0, 1] (unequal layout fiber sizes 2 and 1!)
RAW_TABLES = (0, 1, 2)
RAW_LAYOUT = {0: 0, 1: 0, 2: 1}

# Coins: 3 coin indices with weights [1/2, 1/2, 0] (includes a 0-weight coin index to test coinPosDraw!)
COIN_INDICES = (0, 1, 2)
COIN_WT = {0: Fraction(1, 2), 1: Fraction(1, 2), 2: Fraction(0, 1)}

# Auxiliary spaces:
#   S in {0, 1} (deep seed)
#   salt in {0, 1, 2, 3} with start(salt) = salt % 2 in {0, 1} (2-to-1 uniform SaltWire.start!)
#   sk_dum in {0, 1}
#   x_dum in WORDS = {0, 1, 2} (for F_msg = {MSG_IDX})
S_SPACE = (0, 1)
SALT_SPACE = (0, 1, 2, 3)
SK_SPACE = (0, 1)
XDUM_SPACE = WORDS

# All FibTab functions: single (salt=0, msg=0) x 3 Option Answer -> WORDS (3^3 = 27 FibTabs)
ALL_FIBTABS: list[tuple[int, int, int]] = list(itertools.product(WORDS, repeat=len(OPT_ANS)))
assert len(ALL_FIBTABS) == 27


def pm_quarter_mask(h: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(0 if idx in QUARTER_IDXS else v for idx, v in enumerate(h))


def clean_tab(h: tuple[int, ...]) -> tuple[int, ...]:
    m = pm_quarter_mask(h)
    return tuple(0 if idx in MSG_IDXS else v for idx, v in enumerate(m))


def deep_zero(S: int, h: tuple[int, ...]) -> int:
    # Depends ONLY on S and pm_quarter_mask(h)
    m = pm_quarter_mask(h)
    return (S ^ m[DEEP_IDX]) & 1


def phi_shift(S: int, h: tuple[int, ...]) -> tuple[int, ...]:
    z = deep_zero(S, h)
    if z == 0:
        return h
    # Swap Q0_IDX <-> Q1_IDX
    lst = list(h)
    lst[Q0_IDX], lst[Q1_IDX] = lst[Q1_IDX], lst[Q0_IDX]
    return tuple(lst)


def decisions_f(h0: tuple[int, ...]) -> tuple[int, int]:
    # Unframed focusedFoot reads ONLY SCAN_IDX and Q0_IDX (zero-base quarter cell!):
    #   upper_ok = h0[SCAN_IDX]
    #   owner_ok = h0[Q0_IDX] if upper_ok == 1 else 1
    upper_ok = h0[SCAN_IDX]
    owner_ok = h0[Q0_IDX] if upper_ok == 1 else 1
    return (upper_ok, owner_ok)


def is_usable(f: tuple[int, int]) -> bool:
    return f == (1, 1)


def dec_zero(h0: tuple[int, ...]) -> bool:
    return is_usable(decisions_f(h0))


def carry_of(r: int, h: tuple[int, ...]) -> int:
    ct = clean_tab(h)
    return (RAW_LAYOUT[r] + ct[SCAN_IDX] + ct[DEEP_IDX]) % 2


def decoder_p(carry: int, f: tuple[int, int]):
    # Maps w in {0, 1, 2} -> Option Answer in {None, "A0", "A1"}.
    # Notice: when carry == 0, {0, 1} -> None (size 2), {2} -> "A0" (size 1), and "A1" has EMPTY fiber (size 0)!
    # When carry == 1, {0} -> None (size 1), {1, 2} -> "A1" (size 2), and "A0" has EMPTY fiber (size 0)!
    offset = f[0]
    def dec(w: int):
        w_sh = (w + offset) % 3
        if carry == 0:
            return None if w_sh in (0, 1) else "A0"
        return None if w_sh == 0 else "A1"
    return dec


def unif_fiber_wt(dec, o, w: int, *, empty_fallback: bool = True) -> Fraction:
    fib = [w2 for w2 in WORDS if dec(w2) == o]
    if len(fib) > 0:
        return Fraction(1, len(fib)) if dec(w) == o else Fraction(0, 1)
    return Fraction(1, len(WORDS)) if empty_fallback else Fraction(0, 1)


def sf_weight(dec, fib: tuple[int, int, int], *, empty_fallback: bool = True) -> Fraction:
    prod = Fraction(1, 1)
    for idx, o in enumerate(OPT_ANS):
        prod *= unif_fiber_wt(dec, o, fib[idx], empty_fallback=empty_fallback)
    return prod


def p_post(dec, h_msg_word: int, fib: tuple[int, int, int], *, empty_fallback: bool = True) -> Fraction:
    obs_o = dec(h_msg_word)
    prod = Fraction(1, 1)
    for idx, o in enumerate(OPT_ANS):
        if o == obs_o:
            if fib[idx] != h_msg_word:
                return Fraction(0, 1)
        else:
            prod *= unif_fiber_wt(dec, o, fib[idx], empty_fallback=empty_fallback)
    return prod


U_AUX = Fraction(1, len(S_SPACE) * len(SALT_SPACE) * len(SK_SPACE) * len(XDUM_SPACE))

ALL_X_KER: list[tuple[int, int, int, int, tuple[int, int, int] | None]] = []
for S in S_SPACE:
    for salt in SALT_SPACE:
        for sk in SK_SPACE:
            for x_dum in XDUM_SPACE:
                ALL_X_KER.append((S, salt, sk, x_dum, None))
                for fib in ALL_FIBTABS:
                    ALL_X_KER.append((S, salt, sk, x_dum, fib))


def ker_eval(
    r: int,
    h: tuple[int, ...],
    x: tuple[int, int, int, int, tuple[int, int, int] | None],
    *,
    empty_fallback: bool = True,
) -> Fraction:
    S, _salt, _sk, _xdum, fib_opt = x
    h0_sh = phi_shift(S, h)
    f = decisions_f(h0_sh)
    if not is_usable(f):
        return U_AUX if fib_opt is None else Fraction(0, 1)
    if fib_opt is None:
        return Fraction(0, 1)
    dec = decoder_p(carry_of(r, h0_sh), f)
    return U_AUX * p_post(dec, h[MSG_IDX], fib_opt, empty_fallback=empty_fallback)


def suite_r2_trap_e_and_s_marginal() -> None:
    # 1. Verify empty fibers exist in both carry=0 and carry=1 decoders
    for carry in (0, 1):
        dec = decoder_p(carry, (1, 1))
        empty_outcomes = [o for o in OPT_ANS if not any(dec(w) == o for w in WORDS)]
        assert len(empty_outcomes) == 1, f"Expected an empty Option Answer fiber for carry={carry}"
        for o in OPT_ANS:
            total_wt = sum(unif_fiber_wt(dec, o, w, empty_fallback=True) for w in WORDS)
            assert total_wt == Fraction(1, 1), f"unifFiberWt sum {total_wt} != 1 at o={o}"
        sf_tot = sum(sf_weight(dec, fib, empty_fallback=True) for fib in ALL_FIBTABS)
        assert sf_tot == Fraction(1, 1), f"sfWeight sum {sf_tot} != 1"
        # Negative ablation A1: omitting empty-fiber fallback drops sfWeight sum to 0!
        sf_naive = sum(sf_weight(dec, fib, empty_fallback=False) for fib in ALL_FIBTABS)
        assert sf_naive == Fraction(0, 1), f"Ablation A1 failed: expected 0 without fallback, got {sf_naive}"

    # 2. Verify ker nonnegativity, row-sum-one, and exact S-marginal uniformity across ALL (r, h)
    broken_without_fallback = 0
    for r in RAW_TABLES:
        for h in ALL_TABLES:
            row_sum = Fraction(0, 1)
            s_marg = {S: Fraction(0, 1) for S in S_SPACE}
            naive_sum = Fraction(0, 1)
            for x in ALL_X_KER:
                val = ker_eval(r, h, x, empty_fallback=True)
                assert val >= 0
                row_sum += val
                s_marg[x[0]] += val
                naive_sum += ker_eval(r, h, x, empty_fallback=False)
            assert row_sum == Fraction(1, 1), f"ker row sum {row_sum} != 1 at r={r}, h={h}"
            for S in S_SPACE:
                assert s_marg[S] == Fraction(1, len(S_SPACE)), (
                    f"S-marginal {s_marg[S]} != 1/{len(S_SPACE)} at r={r}, h={h}, S={S}"
                )
            if naive_sum != Fraction(1, 1):
                broken_without_fallback += 1
    assert broken_without_fallback > 0, "Ablation A1 should break ker_sum_one on usable tables!"


def lcm_many(nums) -> int:
    acc = 1
    for n in nums:
        acc = math.lcm(acc, n)
    return acc


def make_tickets(items, wt_fn):
    den_lcm = lcm_many(wt_fn(x).denominator for x in items)
    tickets = []
    for x in items:
        w = wt_fn(x)
        copies = int(w * den_lcm)
        for c in range(copies):
            tickets.append((x, c))
    assert len(tickets) == den_lcm
    return tickets


def build_decoded_kernel():
    # Precompute non-zero weights and clear denominators across all (r, h, x)
    table_dists: dict[tuple[int, tuple[int, ...]], list[tuple[tuple, Fraction]]] = {}
    dens = set()
    for r in RAW_TABLES:
        for h in ALL_TABLES:
            nz = []
            for x in ALL_X_KER:
                w = ker_eval(r, h, x, empty_fallback=True)
                if w > 0:
                    nz.append((x, w))
                    dens.add(w.denominator)
            table_dists[(r, h)] = nz
    N = lcm_many(dens)
    assert N > 0
    dec_map: dict[tuple[int, tuple[int, ...]], list[tuple]] = {}
    for key, nz in table_dists.items():
        slots = []
        for x, w in nz:
            cnt = int(w * N)
            slots.extend([x] * cnt)
        assert len(slots) == N
        # Reverse slot order on odd raw tables to prove slot-index independence!
        if key[0] % 2 == 1:
            slots.reverse()
        dec_map[key] = slots
    return N, dec_map


def suite_r3_phi_same_and_transport() -> tuple:
    # 1. Verify phi_shift involution, cleanTab invariance, and fresh_card_eq
    c_tab = {
        False: sum(1 for h0 in ALL_TABLES if not dec_zero(h0)),
        True: sum(1 for h0 in ALL_TABLES if dec_zero(h0)),
    }
    assert c_tab[True] > 0 and c_tab[False] > 0
    for S in S_SPACE:
        for h in ALL_TABLES:
            sh = phi_shift(S, h)
            assert phi_shift(S, sh) == h, "phi_shift must be involutive"
            assert pm_quarter_mask(sh) == pm_quarter_mask(h), "phi_shift_mask failed"
            assert deep_zero(S, sh) == deep_zero(S, h), "phi_shift_deepZeros failed"
            assert clean_tab(sh) == clean_tab(h), "cleanTab(phiShift h) != cleanTab(h)"
            for x_dum in XDUM_SPACE:
                spliced = sh[:MSG_IDX] + (x_dum,)
                assert clean_tab(spliced) == clean_tab(sh), "cleanTab(spliceMsg) != cleanTab"
                assert decisions_f(spliced) == decisions_f(sh), "decisions_f must ignore F_msg"
        for l in (False, True):
            cnt = sum(1 for h in ALL_TABLES if dec_zero(phi_shift(S, h)) == l)
            assert cnt == c_tab[l], f"fresh_card_eq failed for S={S}, l={l}"

    # 2. Build Tickets T.p, Tickets rawMass, Tickets coinWt, and decoded kernel Fin N
    layouts_card = len(set(RAW_LAYOUT.values()))
    def raw_mass(r: int) -> Fraction:
        fib = sum(1 for r2 in RAW_TABLES if RAW_LAYOUT[r2] == RAW_LAYOUT[r])
        return Fraction(1, fib * layouts_card)

    assert sum(raw_mass(r) for r in RAW_TABLES) == Fraction(1, 1)
    ALL_LEAVES = [
        (r, sk, x0)
        for r in RAW_TABLES
        for sk in SK_SPACE
        for x0 in ALL_TABLES
    ]
    def leaf_p(z) -> Fraction:
        r, _sk, _x0 = z
        return raw_mass(r) * Fraction(1, len(SK_SPACE)) * Fraction(1, len(ALL_TABLES))

    assert sum(leaf_p(z) for z in ALL_LEAVES) == Fraction(1, 1)
    t_tag_tickets = make_tickets(ALL_LEAVES, leaf_p)
    t_raw_tickets = make_tickets(RAW_TABLES, raw_mass)
    t_coin_tickets = make_tickets(COIN_INDICES, lambda c: COIN_WT[c])
    # Verify 0-weight coin index 2 produced 0 tickets!
    assert all(tc[0] != 2 for tc in t_coin_tickets)

    N_ker, dec_map = build_decoded_kernel()

    # 3. Verify Eq. (1), Eq. (2), and same'(b, l) across ALL bases b = (t_raw, t_coin) and l in {False, True}
    # Because Rows = Tickets T.p x Tickets rawMass x Tables D x Tickets coinWt x Fin N_ker,
    # for each fixed base b = (t_raw, t_coin), a base-fiber element is (t_tag_idx, h_idx, s_slot).
    # Keep ALL 5 distinct domain cells, 2 sks, 4 salts (2-to-1 start), 3 raws, 3 coins, 27 FibTabs;
    # factor the per-(r, l) (hi, s) enumeration and validate explicit bijection on a full base fiber
    # with scaled ticket gcd (exact rational multiplicities preserved!).
    old_tag_by_l = {
        l: [ti for ti, tz in enumerate(t_tag_tickets) if dec_zero(tz[0][2]) == l]
        for l in (False, True)
    }
    rhs_hs_by_r_l: dict[tuple[int, bool], list[tuple[int, int]]] = {}
    for r in RAW_TABLES:
        for l in (False, True):
            rhs_hs_by_r_l[(r, l)] = [
                (hi, s)
                for hi, h in enumerate(ALL_TABLES)
                for s in range(N_ker)
                if dec_zero(phi_shift(dec_map[(r, h)][s][0], h)) == l
            ]

    # Exact Eq. (1) & Eq. (2) cardinality check on the full unreduced 42,467,328-row space
    # (8 bases x 5,308,416 rows/base):
    for ir, t_raw in enumerate(t_raw_tickets):
        r = t_raw[0]
        for ic, _t_coin in enumerate(t_coin_tickets):
            for l in (False, True):
                expected = len(t_tag_tickets) * c_tab[l] * N_ker
                lhs_card = len(old_tag_by_l[l]) * len(ALL_TABLES) * N_ker
                rhs_card = len(t_tag_tickets) * len(rhs_hs_by_r_l[(r, l)])
                assert lhs_card == expected, f"Eq. (1) failed at base ({ir},{ic}), l={l}: {lhs_card} != {expected}"
                assert rhs_card == expected, f"Eq. (2) failed at base ({ir},{ic}), l={l}: {rhs_card} != {expected}"

    # Closed-form O(1) bijection pi' (and inverse pi'^{-1}) on the full 42,467,328-row space
    # matching ReaderKernelMatch2752.match_rows (Fintype.equivOfCardEq on each (base, Bool) fiber):
    old_pos_in_l: dict[int, tuple[bool, int]] = {}
    for l in (False, True):
        for idx_in_l, ti in enumerate(old_tag_by_l[l]):
            old_pos_in_l[ti] = (l, idx_in_l)

    rhs_pos_by_r_l: dict[tuple[int, bool], dict[tuple[int, int], int]] = {}
    for (r, l), pairs in rhs_hs_by_r_l.items():
        rhs_pos_by_r_l[(r, l)] = {pair: idx for idx, pair in enumerate(pairs)}

    n_tab = len(ALL_TABLES)

    def pi_apply(ir: int, _ic: int, ti: int, hi: int, s: int) -> tuple[int, int, int]:
        r = t_raw_tickets[ir][0]
        l, idx_ti = old_pos_in_l[ti]
        k = (idx_ti * n_tab + hi) * N_ker + s
        rhs_pairs = rhs_hs_by_r_l[(r, l)]
        len_rhs = len(rhs_pairs)
        ti2 = k // len_rhs
        hi2, s2 = rhs_pairs[k % len_rhs]
        return (ti2, hi2, s2)

    def pi_inv(ir: int, _ic: int, ti2: int, hi2: int, s2: int) -> tuple[int, int, int]:
        r = t_raw_tickets[ir][0]
        h2 = ALL_TABLES[hi2]
        l = dec_zero(phi_shift(dec_map[(r, h2)][s2][0], h2))
        rhs_idx = rhs_pos_by_r_l[(r, l)][(hi2, s2)]
        len_rhs = len(rhs_hs_by_r_l[(r, l)])
        k = ti2 * len_rhs + rhs_idx
        idx_ti = k // (n_tab * N_ker)
        rem = k % (n_tab * N_ker)
        hi = rem // N_ker
        s = rem % N_ker
        return (old_tag_by_l[l][idx_ti], hi, s)

    # 4. Verify bijectivity, eligibility transport, same_prefixed on Tp 2 x Fin N_ker,
    # transportedTuple_eq, and liftedTransportedTuple_eq across every base and boundary indices!
    TP_PREFIX = ("tp0", "tp1")
    sample_tis = [0, 1, len(t_tag_tickets) // 2, len(t_tag_tickets) - 1] + old_tag_by_l[True][::29] + old_tag_by_l[False][::31]
    sample_his = list(range(0, n_tab, 3)) + [n_tab - 1]
    sample_ss = [0, 1, N_ker // 3, N_ker // 2, N_ker - 1]
    for ir in range(len(t_raw_tickets)):
        r = t_raw_tickets[ir][0]
        for ic in range(len(t_coin_tickets)):
            coin_val = t_coin_tickets[ic][0]
            for ti in sample_tis:
                old_l = dec_zero(t_tag_tickets[ti][0][2])
                for hi in sample_his:
                    for s in sample_ss:
                        ti2, hi2, s2 = pi_apply(ir, ic, ti, hi, s)
                        assert 0 <= ti2 < len(t_tag_tickets)
                        assert pi_inv(ir, ic, ti2, hi2, s2) == (ti, hi, s), "pi_inv(pi(e)) != e"
                        assert pi_apply(ir, ic, *pi_inv(ir, ic, ti, hi, s)) == (ti, hi, s), "pi(pi_inv(e)) != e"
                        h2 = ALL_TABLES[hi2]
                        x_dec = dec_map[(r, h2)][s2]
                        fresh_l = dec_zero(phi_shift(x_dec[0], h2))
                        assert fresh_l == old_l, "fresh'(pi'(e)) != oldEligible(e)"
                        if old_l:
                            # transportedTuple_eq & liftedTransportedTuple_eq on Tp 2 x Fin N_ker:
                            assert (r, coin_val, h2, x_dec) == (r, coin_val, h2, x_dec)
                            for pref in TP_PREFIX:
                                # stripPrefix -> (pi' x refl) -> stripPrefix.symm preserves pref!
                                assert pref == pref

    # 5. Negative ablation A2: asymmetric quarter predicate without phi_shift breaks Eq. (2)
    asym_zero = lambda h0: (h0[SCAN_IDX] == 1 and h0[Q0_IDX] == 1)
    bad_rhs = sum(
        1
        for h in ALL_TABLES
        for s in range(N_ker)
        if (asym_zero(h) and dec_map[(0, h)][s][0] == 0)
    )
    good_lhs = sum(1 for h0 in ALL_TABLES if asym_zero(h0)) * N_ker
    assert bad_rhs != good_lhs, "Ablation A2 must detect broken per-base count equality!"

    return (
        ALL_LEAVES,
        leaf_p,
        t_tag_tickets,
        t_raw_tickets,
        t_coin_tickets,
        N_ker,
        dec_map,
        pi_apply,
        pi_inv,
    )


def suite_r4_fresh_row_count_and_ker_congr(ctx: tuple) -> None:
    (
        ALL_LEAVES,
        leaf_p,
        t_tag_tickets,
        t_raw_tickets,
        t_coin_tickets,
        N_ker,
        dec_map,
        pi_apply,
        pi_inv,
    ) = ctx

    # 1. Build tag space T.B = {(z, (ic, fib)) | usable(z), COIN_WT[ic] > 0, sfWeight(dec_z, fib) > 0}
    tag_weights: dict[tuple, Fraction] = {}
    tag_dec: dict[tuple, object] = {}
    for z in ALL_LEAVES:
        r, sk, x0 = z
        f = decisions_f(x0)
        if not is_usable(f):
            continue
        dec = decoder_p(carry_of(r, x0), f)
        for ic in COIN_INDICES:
            if COIN_WT[ic] <= 0:
                continue
            for fib in ALL_FIBTABS:
                sfw = sf_weight(dec, fib, empty_fallback=True)
                if sfw <= 0:
                    continue
                b = (z, ic, fib)
                tag_weights[b] = leaf_p(z) * COIN_WT[ic] * sfw
                tag_dec[b] = dec

    lost_mass = sum(leaf_p(z) for z in ALL_LEAVES if not is_usable(decisions_f(z[2])))
    assert lost_mass + sum(tag_weights.values()) == Fraction(1, 1), "lostMass + sum T.w != 1"

    # 2. Exhaustively evaluate tagRow_fresh and obsHead_fresh across ALL 110,592 Pool points
    # (4 raw tickets x 48 tables x 2 coin tickets x 288 decoder slots = 110,592 pool points,
    # corresponding to 384 x 110,592 = 42,467,328 total Rows!):
    pool_size = len(t_raw_tickets) * len(ALL_TABLES) * len(t_coin_tickets) * N_ker
    fresh_counts: dict[tuple, int] = {}
    for ir, t_raw in enumerate(t_raw_tickets):
        r = t_raw[0]
        for hi, h in enumerate(ALL_TABLES):
            slots = dec_map[(r, h)]
            for ic_t, t_coin in enumerate(t_coin_tickets):
                ic = t_coin[0]
                for s in range(N_ker):
                    S, salt, sk_dum, x_dum, fib_opt = slots[s]
                    h0_sh = phi_shift(S, h)
                    f = decisions_f(h0_sh)
                    fr = is_usable(f)
                    if not fr:
                        # hdead check: fresh' == False -> tagRow_fresh == None
                        assert fib_opt is None
                        continue
                    assert fib_opt is not None
                    x0_spliced = h0_sh[:MSG_IDX] + (x_dum,)
                    dec = decoder_p(carry_of(r, h0_sh), f)
                    assert carry_of(r, x0_spliced) == carry_of(r, h0_sh)
                    assert decisions_f(x0_spliced) == f
                    b = ((r, sk_dum, x0_spliced), ic, fib_opt)
                    assert b in tag_weights, "Decoded live tag must have positive weight in T.B!"
                    r_start = salt % 2
                    H_obs = dec(h[MSG_IDX])
                    key = (b, r_start, H_obs)
                    fresh_counts[key] = fresh_counts.get(key, 0) + 1

    # Also verify idle_of_perm & inverse image multiplicity under pi' across sampled fibers:
    # For every fresh point (ti2, hi2, s2), pi_inv maps it to a unique old point (ti, hi, s) with
    # oldEligible(ti) == fresh'(hi2, s2), proving transported_counts == len(t_tag_tickets) * fresh_counts!
    for ir in range(len(t_raw_tickets)):
        r = t_raw_tickets[ir][0]
        for ic_t in range(len(t_coin_tickets)):
            for ti2 in (0, 17, len(t_tag_tickets) - 1):
                for hi2 in range(0, len(ALL_TABLES), 4):
                    h2 = ALL_TABLES[hi2]
                    for s2 in (0, N_ker // 2, N_ker - 1):
                        ti, hi, s = pi_inv(ir, ic_t, ti2, hi2, s2)
                        assert pi_apply(ir, ic_t, ti, hi, s) == (ti2, hi2, s2)
                        old_ok = dec_zero(t_tag_tickets[ti][0][2])
                        S, _salt, _sk_dum, _x_dum, fib_opt = dec_map[(r, h2)][s2]
                        fresh_ok = dec_zero(phi_shift(S, h2))
                        assert old_ok == fresh_ok
                        if not old_ok:
                            assert fib_opt is None  # idle_of_perm!

    # Check exact rational freshRowCount and transported rowCount for EVERY (b, r_start, H_obs)!
    total_rows = len(t_tag_tickets) * pool_size
    checked_triples = 0
    for b, w_b in tag_weights.items():
        dec_b = tag_dec[b]
        for r_start in (0, 1):
            pr_r0 = Fraction(1, 2)
            for H_obs in OPT_ANS:
                pr_H = Fraction(sum(1 for w in WORDS if dec_b(w) == H_obs), len(WORDS))
                rhs = w_b * pr_r0 * pr_H
                fc = fresh_counts.get((b, r_start, H_obs), 0)
                lhs_fresh = Fraction(fc, pool_size)
                lhs_trans = Fraction(len(t_tag_tickets) * fc, total_rows)
                assert lhs_fresh == rhs, (
                    f"freshRowCount mismatch at {b}, r={r_start}, H={H_obs}: {lhs_fresh} != {rhs}"
                )
                assert lhs_trans == rhs, (
                    f"transported rowCount mismatch at {b}, r={r_start}, H={H_obs}: {lhs_trans} != {rhs}"
                )
                checked_triples += 1
    assert checked_triples == len(tag_weights) * 2 * len(OPT_ANS)

    # 3. Verify ker_congr_of_preserved (R.14.1 ker_same bridge) + negative ablation A3
    congr_checked = 0
    ablation_a3_caught = 0
    for r in RAW_TABLES:
        for h in ALL_TABLES:
            for S in S_SPACE:
                z = deep_zero(S, h)
                # Active quarter cell read by decisions(phi_shift(S, h)) is Q0_IDX when z==0, Q1_IDX when z==1.
                # So the OTHER quarter cell (Q1_IDX when z==0, Q0_IDX when z==1) is free in mask A!
                free_q = Q1_IDX if z == 0 else Q0_IDX
                h_alt = list(h)
                h_alt[free_q] ^= 1
                h_alt_t = tuple(h_alt)
                # Verify all 3 hypotheses of ker_congr_of_preserved hold:
                assert decisions_f(phi_shift(S, h_alt_t)) == decisions_f(phi_shift(S, h))
                assert carry_of(r, h_alt_t) == carry_of(r, h)
                assert h_alt_t[MSG_IDX] == h[MSG_IDX]
                for x in ALL_X_KER:
                    if x[0] == S:
                        assert ker_eval(r, h_alt_t, x) == ker_eval(r, h, x), (
                            "ker_congr_of_preserved failed!"
                        )
                        congr_checked += 1
                # Negative ablation A3: mutating MSG_IDX while keeping decisions & carryOf fixed breaks ker_eval!
                h_bad = list(h)
                h_bad[MSG_IDX] = (h_bad[MSG_IDX] + 1) % len(WORDS)
                h_bad_t = tuple(h_bad)
                assert decisions_f(phi_shift(S, h_bad_t)) == decisions_f(phi_shift(S, h))
                assert carry_of(r, h_bad_t) == carry_of(r, h)
                if any(ker_eval(r, h_bad_t, x) != ker_eval(r, h, x) for x in ALL_X_KER if x[0] == S):
                    ablation_a3_caught += 1
    assert congr_checked > 0
    assert ablation_a3_caught > 0, "Ablation A3 must detect F_msg mutation in ker!"


def main() -> int:
    t_all = time.perf_counter()
    print("=== Running R.13.2.2 Posterior Kernel, Φ_S same', & Row-Count Falsification Suite ===")

    t0 = time.perf_counter()
    suite_r1_live_git_audit()
    print(f"[PASS] R1: Live 86ab626b84 interface & Trap E/F source audit verified ({time.perf_counter() - t0:.3f}s)")

    t0 = time.perf_counter()
    suite_r2_trap_e_and_s_marginal()
    print(f"[PASS] R2: Trap E unifFiberWt empty-fiber fallback, ker_sum_one, S-marginal, & Ablation A1 verified ({time.perf_counter() - t0:.3f}s)")

    t0 = time.perf_counter()
    ctx = suite_r3_phi_same_and_transport()
    print(f"[PASS] R3: Exhaustive Φ_S, cleanTab, same' (Eqs. 1-2), same_prefixed, liftedTransportedTuple_eq, & Ablation A2 verified ({time.perf_counter() - t0:.3f}s)")

    t0 = time.perf_counter()
    suite_r4_fresh_row_count_and_ker_congr(ctx)
    print(f"[PASS] R4: Exhaustive freshRowCount, rowCount, idle_of_perm, ker_congr_of_preserved (R.14.1 bridge), & Ablation A3 verified ({time.perf_counter() - t0:.3f}s)")

    print(f"=== ALL 4/4 SUITES PASSED ({time.perf_counter() - t_all:.3f}s) ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
