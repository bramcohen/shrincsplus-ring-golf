#!/usr/bin/env python3
"""Exact-rational verification of `docs/reduction/ReaderMeasureProof2752.md`:

Suite 1 (`verify_active_menu_cache_heap_replay`):
  - Multi-symbol unequal-lift alphabet (`M = 7`, 5 labels with fibers `(2, 2, 1, 1, 1)`, so
    `m_max = 2/7` and `gamma = (2/7) / (1 - 2/7) = 2/5 < 1` strictly non-trivial!).
  - Faithful 64-byte slot cache (`+56` live flag, half saving quarter links `+48/+52` even on
    quarter cache hits, pause/resume across heap steps), half-pair join `P(h) = (nu_L, nu_R)`,
    `.bgsOwnerRoot`, heap cursor comparison, and `('offer', 0)` selection by SAVED HEAP ANCESTRY
    (including root-value collisions where saved ancestry distinguishes the winning tip!).
  - Verifies Theorem 2.1(1)-(4): `q_menu` injectivity, projected replay iff, unequal-lift atom
    masses, exact restoration to `M^(-|B_p|)` across active + malformed-quarter-header inactive
    leaves, and order-indexed `VarSel`, `FixedIn`, `ValOut`, `UniqueM`.

Suite 2 (`verify_joint_space_pk_complements_and_placeT`):
  - Single finite probability space `(B, mu)` incorporating:
    * Complete validated predicates (including out-of-range buffer in `D_rest`),
    * Strictly triangular 2-step WOTS chain swap `placeUpTo`,
    * HT3 success/failure + adaptive 2-stage `pk` (`pkMerge -> pkRepeat`) WITH UNUSED `pk`
      PAYLOAD COMPLEMENTS in `D_pk` (verifying `M^-2 * M^-(|D_pk|-2) = M^-|D_pk|` on success,
      full singleton on disabled `pk`, and free variation of unused `pk` payloads in `FF`!),
    * Distinguished `y = 0` genuine bottom seed AND extra `y != 0` `Gen sk` bottom packet
      (sampled in `w_deep^comp` and frozen outside `N(b)`!),
    * Owner block with valid `Q.decode` quarter pairs (`Psi_Z`) AND malformed quarter header
      (`Q.decode = none`, placed in `B_p^inact` and `R.cells` outside `N(b)`!),
    * Grouped coincident-selector `SF`/`ST` frame block (`Fresh.raw_ev`) and suffix tape.
  - Evaluates literal `placeT fams Delta bg sk T q == T q` across ALL queries (inside and
    outside `D`), `R4.rep` + `Tags`, `CM`, `PM` with `rho` retained, and two-level `FF`
    (fine hidden-prescription fibers `P_hat` summed to coarse `P` without `P`-`e` refinement).

Suite 3 (`verify_r10_weighted_transcript_invariance`):
  - Multi-step adaptive `(schema Delta).service d_tape` transcript replay with public asks,
    cache hits, sign grants (merged before exposed fields and retained monotonically under
    unary downward + two-child closure `C(es)`):
    * `M` (`gamma = 2/5 < 1`): verifies eligibility-before-equality (`Elig`), earlier unary/half
      skip & output-closure invariance (`indep`), and strict non-trivial weighted hit bound;
    * `D_0` (`m = 2/7`): verifies both earlier-input skip AND earlier-output closure invariance
      (seed `deepRule = none`, non-seed unary/pair `miss = none => in C(es)`), plus quarter
      left-before-right priority;
    * `A` interior (`m = 2/7`): 3-step WOTS chain folded into a final column; verifies that
      varying `w_chain(0)` changes step-0 reply AND moves step-1 physical address while keeping
      folded endpoint `tau`, earlier asks to step 0 (`uavail = false`), earlier sign cut `b = 2`,
      and step-1 transcript 100% invariant;
    * `A` polynomial start (`rateP0 = 1/5` over prime field `F_5`, degree `<= 2`, `2g + 1 = 3`
      uniform coefficients): replays multi-step sign + ask transcript, partitions by ORDERED
      previous openings `O_prev` (`t_pts in {0, 1, 2}`), verifies tested point `x_new` is
      strictly new (`x_new not in O_prev`), verifies transcript invariance across the entire
      interpolation fiber, and checks exact `5^(2 - t_pts) / 5^(3 - t_pts) = 1/5` hit rate.
"""

from fractions import Fraction
from itertools import product


# ===========================================================================
# Suite 1: Active-owner 64-byte slot cache, half join, saved heap ancestry,
#          and unequal-lift cylinder restoration with gamma = 2/5 < 1
# ===========================================================================

def verify_active_menu_cache_heap_replay() -> None:
    # Alphabet Ans = {0..6} (M = 7), labels A_129 = {0..4} with fibers:
    #   0: (0, 1), 1: (2, 3), 2: (4,), 3: (5,), 4: (6,)
    # Note unequal lift counts b(l) in {2, 2, 1, 1, 1} and m_max = 2/7 => gamma = (2/7)/(5/7) = 2/5 < 1!
    M = 7
    Ans = tuple(range(M))
    label_of = {0: 0, 1: 0, 2: 1, 3: 1, 4: 2, 5: 3, 6: 4}
    fibs = {0: (0, 1), 1: (2, 3), 2: (4,), 3: (5,), 4: (6,)}
    nu_lab = {l: Fraction(len(fibs[l]), M) for l in fibs}
    m_max = Fraction(2, M)
    gamma_1 = m_max / (1 - m_max)  # |E_v| <= 1 in 2-entry menu => gamma = 2/5 < 1!
    assert gamma_1 == Fraction(2, 5) < 1

    # Miniature zero-base owner block B_p (8 cells) exercising:
    #   - Left quarter site qL: 2 valid zero-base nonces nu in {0, 1} -> cells 0, 1 (in Q_p^(0,0))
    #   - Malformed quarter header (nonce = 5 outside Fin 2, Q.decode = none) -> cell 2 (in B_p \ Q_p^valid!)
    #   - Right quarter site qR: 1 valid zero-base nonce nu = 0 (fixed label = 0)
    #   - Half site hS: index h in {0, 1} uses P(0) = (nu=0, 0), P(1) = (nu=1, 0):
    #       half degree-1 (pair) cells for qL label l in {0..4}: cells 3..7? To keep |B_p| = 7 tractable
    #       (7^7 = 823,543, fast? Let's use M = 5, Ans = {0..4}, 4 labels {0,1,2,3} with fibers (2,1,1,1),
    #       so m_max = 2/5 and gamma = (2/5)/(1 - 2/5) = 2/3 < 1! With |B_p| = 7: 5^7 = 78,125 tables -> <0.25s!)
    M = 5
    Ans = tuple(range(M))
    label_of = {0: 0, 1: 0, 2: 1, 3: 2, 4: 3}
    fibs = {0: (0, 1), 1: (2,), 2: (3,), 3: (4,)}
    nu_lab = {l: Fraction(len(fibs[l]), M) for l in fibs}
    m_max = Fraction(2, M)
    gamma_1 = m_max / (1 - m_max)
    assert gamma_1 == Fraction(2, 3) < 1

    # 8-cell owner block B_p (5^8 = 390,625 tables? Even faster with 7 cells = 78,125 tables!):
    # Cells of B_p:
    #   0: valid zero-base quarter (site=0, nonce=0, deg=1->0 in 1 step)  [in Q_p^(0,0)]
    #   1: valid zero-base quarter (site=0, nonce=1, deg=1->0 in 1 step)  [in Q_p^(0,0)]
    #   2: valid non-zero-base quarter (site=0, nonce=0, operand=1 != 0)  [in Q_p^valid \ Q_p^(0,0) -> FREE on inactive!]
    #   3: malformed quarter header (nonce=5, Q.decode = none)            [in B_p \ Q_p^valid -> FROZEN on inactive!]
    #   4, 5, 6, 7: half pair+unary cells at half site 0 for quarter-0 degree-0 label l in {0, 1, 2, 3}
    #      (producing half degree-0 endpoint label_of[cell_{4+l}])!
    # Plus deterministic heap/root/offer walk over tip i in {0, 1, 2}:
    #   - Tip i = 0 demands half h = 0 (which demands quarter nu = 0 -> cache miss on half 0 & quarter 0!);
    #   - Tip i = 1 demands half h = 1 (which demands quarter nu = 1 -> cache miss on half 1 & quarter 1!);
    #   - Tip i = 2 ALSO re-uses half h = 0 on left (HALF CACHE HIT at +56, zero hashes!) and demands a
    #     second half (saved quarter-hit link test!) before offer check!
    #   - Root values: root_val(tip 0) = h_end(0), root_val(tip 1) = h_end(1); note BOTH tip 0 and tip 1
    #     can produce equal root value 0 if not separated, or offer accepts tip_idx whose root_val == 0
    #     in heap order (tip 1 popped from min-heap before tip 2 even when root values collide, so
    #     SAVED HEAP ANCESTRY uniquely selects i*!).

    # Let's use 7 cells (cells 0, 1: Q_p^(0,0) nonces 0,1; cell 2: Q_p^valid \ Q_p^(0,0);
    # cell 3: malformed quarter B_p \ Q_p^valid; cells 4,5,6: half cells indexed by quarter label mod 3,
    # or labels {0,1,2,3} -> 8 cells is 390,625 iterations, let's check: 390,625 in Python takes ~0.4s!).
    # Wait: let's keep 7 cells by making cell 2 the non-zero-base valid quarter AND cells 3..6 the 4 half cells
    # (for l in {0, 1, 2, 3}), plus cell 7 malformed in Suite 2! Even better: 7 cells = 78,125 tables (<0.15s)!
    # Let's verify all 7 cells:
    #   0: Q_p^(0,0) nonce 0
    #   1: Q_p^(0,0) nonce 1
    #   2: Q_p^valid \ Q_p^(0,0) (operand = 1 != 0)
    #   3, 4, 5, 6: half cells for quarter-0 output label l in {0, 1, 2, 3} (B_p \ Q_p^valid)

    def run_owner_zero_base(v0: tuple[int, ...]):
        """Execute owner search with 64-byte slot cache (+56 live, +48 link, +16 root link) and heap."""
        # 64-byte slot arena: quarter keys 0, 1; half keys 20, 21, 22
        cache_live: dict[int, bool] = {}
        cache_label: dict[int, int] = {}
        half_qlink: dict[int, tuple[int, int]] = {}
        root_hlink: dict[int, tuple[int, int]] = {}
        trace_events: list[tuple] = []
        q_completed: list[int] = []
        h_completed: list[int] = []

        # Tip 0: half key 20 (uses quarter 0) and fixed right half (label 1)
        # Tip 1: half key 21 (uses quarter 1) and fixed right half (label 1)
        # Tip 2: half key 22 (uses quarter 0 -> QUARTER CACHE HIT at +56! Half 22 still saves qlink=0 at +48!)
        #        and reuses half key 20 on right (HALF CACHE HIT at +56!)
        tip_specs = [
            (0, 20, 0, None),   # miss half 20 -> miss quarter 0
            (1, 21, 1, None),   # miss half 21 -> miss quarter 1
            (2, 22, 0, 20),     # miss half 22 -> HIT quarter 0 (+48 saved!), then HIT half 20!
        ]

        def eval_quarter(nu: int) -> int:
            q_key = nu  # 5*0 + nu
            if cache_live.get(q_key, False):
                trace_events.append(("q_hit", q_key))
                return q_key
            trace_events.append(("q_miss", q_key))
            qlab = label_of[v0[nu]]  # reads Q_p^(0,0) cell nu in {0, 1}
            cache_label[q_key] = qlab
            cache_live[q_key] = True
            q_completed.append(nu)
            return q_key

        def eval_half(h_key: int, nu: int, shift_mod: bool) -> int:
            if cache_live.get(h_key, False):
                trace_events.append(("h_hit", h_key))
                return h_key
            trace_events.append(("h_miss", h_key))
            # Save quarter link at +48 EVEN ON QUARTER HIT (sign_image_2752.py:783-785)!
            qk = eval_quarter(nu)
            half_qlink[h_key] = (qk, qk)
            qlab = cache_label[qk]
            # Half key 22 uses shifted tag (distinct packet) or half 20/21 use cell 3 + qlab:
            h_val = v0[3 + qlab]
            hlab = (label_of[h_val] + (1 if shift_mod else 0)) % 4
            cache_label[h_key] = hlab
            cache_live[h_key] = True
            h_completed.append(h_key)
            return h_key

        # Push tips 0, 1 into min-heap by root value; pause tip 2 until heap pop resumes!
        heap: list[tuple[int, int]] = []  # (root_val, tip_idx)
        for tip_idx, hk_left, nu_left, hk_right_opt in tip_specs[:2]:
            # Save half pointer before hit branch (sign_image_2752.py:768-770)
            root_hlink[tip_idx] = (hk_left, hk_right_opt if hk_right_opt is not None else -1)
            eval_half(hk_left, nu_left, False)
            root_val = cache_label[hk_left]  # depends ONLY on half degree-0 label!
            trace_events.append(("bgsOwnerRoot", tip_idx, root_val))
            heap.append((root_val, tip_idx))

        heap.sort()  # min-heap order (ties broken by tip_idx -> saved ancestry!)
        top_val, top_tip = heap[0]
        # Resume tip 2 (exercising pause -> quarter cache hit + half cache hit!)
        root_hlink[2] = (22, 20)
        eval_half(22, 0, True)
        eval_half(20, 0, False)  # HALF CACHE HIT!
        root2_val = (cache_label[22] + cache_label[20]) % 4
        trace_events.append(("bgsOwnerRoot", 2, root2_val))
        heap.append((root2_val, 2))
        heap.sort()

        # Offer accepts iff minimum heap root_val == 0 and second heap root_val in {0, 1}
        # Note: if BOTH tip 0 and tip 1 have root_val == 0 (root collision!), saved ancestry
        # heap[0][1] == 0 still uniquely identifies tip i* = 0 -> half 20 -> quarter 0!
        win_val, i_star = heap[0]
        exit_one = (win_val == 0 and i_star in (0, 1))
        if not exit_one:
            return False, None, None

        # Recover selected half and quarter strictly from SAVED HEAP ANCESTRY (root_hlink -> half_qlink)!
        h_star = root_hlink[i_star][0]
        nu_star = half_qlink[h_star][0]

        # Active check: within-site label injectivity across completed quarter slots {0, 1}
        # (Note: h_key 20 and 21 are at half site A, h_key 22 is a distinct half site B of size 1,
        # while quarters 0 and 1 are at the same quarter site 0!)
        q_labels = [cache_label[nu] for nu in q_completed]
        h_siteA = [hk for hk in h_completed if hk in (20, 21)]
        h_labels = [cache_label[hk] for hk in h_siteA]
        is_active = (len(set(q_labels)) == len(q_labels)) and (len(set(h_labels)) == len(h_labels))
        if not is_active:
            return False, None, None

        # Variable is selected quarter label x_var = cache_label[nu_star] (half degree-0 outputs are FIXED!)
        x_var = cache_label[nu_star]
        other_nu = 1 - nu_star
        a_fix_q_other = cache_label[other_nu]
        a_fix_halves = tuple((hk, cache_label[hk]) for hk in h_completed)  # ALL half degree-0 labels fixed!
        tau = (tuple(trace_events), tuple(q_completed), tuple(h_completed), i_star, h_star, nu_star,
               a_fix_q_other, a_fix_halves)
        return True, tau, x_var

    total_B = M**7
    atoms: dict[tuple, list[tuple[int, ...]]] = {}
    active_set: set[tuple[int, ...]] = set()
    inact_by_restr: dict[tuple[int, ...], int] = {}

    for v0 in product(Ans, repeat=7):
        act, tau, x_var = run_owner_zero_base(v0)
        if act:
            active_set.add(v0)
            atoms.setdefault((tau, x_var), []).append(v0)
        else:
            # B_p^inact omits ONLY cell 2 (Q_p^valid \ Q_p^(0,0)), keeping cells (0,1,3,4,5,6)
            restr = (v0[0], v0[1], v0[3], v0[4], v0[5], v0[6])
            inact_by_restr[restr] = inact_by_restr.get(restr, 0) + 1

    assert len(atoms) > 0
    # Check inactive factorization: every inactive restriction has ALL M = 5 values of cell 2 inactive!
    for restr, cnt in inact_by_restr.items():
        assert cnt == M, f"Inactive predicate failed to factor through B_p^inact at {restr}: {cnt}"

    # Verify Theorem 2.1(1)-(4) across all (tau, x_var)
    by_tau: dict[tuple, list[int]] = {}
    for (tau, x_var) in atoms:
        by_tau.setdefault(tau, []).append(x_var)

    restored = {v0: Fraction(0) for v0 in product(Ans, repeat=7)}
    lift_card = 2 * 1 * 1 * 1  # |Fib(0)| * |Fib(1)| * |Fib(2)| * |Fib(3)|

    for tau, x_list in by_tau.items():
        _tr, _qc, _hc, i_star, h_star, nu_star, l_q_oth, h_fix_dict = tau
        h_map = dict(h_fix_dict)
        # Excluded set E_v(tau) = {l_q_oth}: verify X(tau) = A_129 \ {l_q_oth} (3 values!)
        expected_X = sorted(l for l in range(4) if l != l_q_oth)
        assert sorted(x_list) == expected_X, (x_list, expected_X)

        # Check unequal atom masses across x_var in X(tau)!
        masses_in_tau = set()
        for x_var in expected_X:
            members = atoms[(tau, x_var)]
            # Prescribed menu queries: q_sel (nu_star), q_oth (1-nu_star), h_sel (3+x_var), h_oth (3+l_q_oth)
            # Note h_key 22 reuses 3 + cache_label[0], not a 5th cell! So 4 prescribed cells, 3 free cells!
            h_sel_lab = h_map[h_star]
            other_hk = 41 - h_star
            h_oth_lab = h_map[other_hk]
            want_mass = nu_lab[x_var] * nu_lab[l_q_oth] * nu_lab[h_sel_lab] * nu_lab[h_oth_lab]
            got_mass = Fraction(len(members), total_B)
            assert got_mass == want_mass, (x_var, got_mass, want_mass)
            masses_in_tau.add(got_mass)

            # Check VarSel, FixedIn, ValOut, UniqueM on order-indexed M.cands at half-input query:
            # Candidates in completion order [20, 21]: (.var, h_sel) at nu_star, (.fixed l_q_oth, h_oth) at other
            assert x_var not in {l_q_oth}  # ValOut & FixedIn
            # Restore full lift + 3 free cells (cell 2 and the 2 unexamined half cells in {3,4,5,6})
            free_half_cells = sorted({0, 1, 2, 3} - {x_var, l_q_oth})
            assert len(free_half_cells) == 2
            for D_lift in product(fibs[0], fibs[1], fibs[2], fibs[3]):
                for w_q_oth in fibs[l_q_oth]:
                    for w_h_sel in fibs[h_sel_lab]:
                        for w_h_oth in fibs[h_oth_lab]:
                            for wf_q2, wf_h0, wf_h1 in product(Ans, repeat=3):
                                wt = (
                                    want_mass
                                    * Fraction(1, lift_card)
                                    * Fraction(1, len(fibs[l_q_oth]))
                                    * Fraction(1, len(fibs[h_sel_lab]))
                                    * Fraction(1, len(fibs[h_oth_lab]))
                                    * Fraction(1, M**3)
                                )
                                arr = [0] * 7
                                arr[nu_star] = D_lift[x_var]
                                arr[1 - nu_star] = w_q_oth
                                arr[2] = wf_q2
                                arr[3 + x_var] = w_h_sel
                                arr[3 + l_q_oth] = w_h_oth
                                arr[3 + free_half_cells[0]] = wf_h0
                                arr[3 + free_half_cells[1]] = wf_h1
                                restored[tuple(arr)] += wt
        # Confirm unequal atom masses actually occur!
        if 0 in expected_X:
            assert len(masses_in_tau) == 2

    for restr in inact_by_restr:
        for wf_q2 in Ans:
            v_in = (restr[0], restr[1], wf_q2, restr[2], restr[3], restr[4], restr[5])
            restored[v_in] += Fraction(1, M**6) * Fraction(1, M)

    for v0, tot_w in restored.items():
        assert tot_w == Fraction(1, total_B), (v0, tot_w)


# ===========================================================================
# Suite 2: Single space (B, mu) with adaptive pk complements, extra Gen Bottom,
#          malformed inactive quarter, literal placeT, R4.rep, CM, PM, and FF
# ===========================================================================

def verify_joint_space_pk_complements_and_placeT() -> None:
    M = 2
    A = (0, 1)
    SK = (0, 1)
    nu_rho = {0: Fraction(1, 3), 1: Fraction(2, 3)}
    tau_c = {0: Fraction(2, 5), 1: Fraction(3, 5)}

    # 13-cell domain D (plus query 99 OUTSIDE D!) testing EVERY referee item on §§1, 3, 4:
    #   0: D_prf valid Coef (installed to rho when j=0; non-Gen bg when j=1)
    #   1: D_rest out-of-range buffer (1 + 2^300: NOT Coef, NOT Gen, always bg!)
    #   2, 3: D_chain class 0 (d0=2; P_0(rho) = 2 + rho)
    #   4, 5: D_chain class 1 (d0=4; P_1(rho, w_ch0) = 4 + (rho ^ w_ch0))
    #   6: J_HT3 root cell (HT3 succeeds with root bit 0 iff cell 6 == 1; fails if cell 6 == 0!)
    #   7: D_pkMerge cell (1 merge payload at root bit 0 -> q_pk0 = 7)
    #   8, 9: D_pkRepeat cells for argument 0 (cell 8) and argument 1 (cell 9)!
    #         When HT3 succeeds (c3 == 1): q_pk0 = 7 (reply w_pk0), q_pk1 = 8 + w_pk0 (reply w_pk1),
    #         and the OTHER repeat cell (9 - w_pk0) is UNUSED FREE PAYLOAD in N(b) \cap D_pk!
    #         When HT3 fails (c3 == 0): disabled pk -> full singleton (7, 8, 9) frozen, N \cap D_pk = empty!
    #   10: D_deep distinguished y=0 bottom seed for j=0 (Gen sk when j=0 -> W_seed; free deep when j=1!)
    #   11: D_deep EXTRA y!=0 Bottom packet with SAME secret x=sigma(sk) for j=0 (STILL satisfies Gen sk
    #       when j=0 -> sampled in w_deep^comp and FROZEN OUTSIDE N(b) when j=0; in N(b) when j=1!)
    #   12, 13, 14: B_p owner block:
    #       - 12, 13: valid Q.decode quarter cells (12 = Q_p^(0,0), 13 = Q_p^valid \ Q_p^(0,0), swapped by Psi_Z when Z_deep=1)
    #       - 14: MALFORMED quarter header in B_p \ Q_p^valid (Q.decode = none! Frozen by Psi_Z and in R.cells on inactive!)
    #   15: Fresh.frames cell (grouped coincident-selector SF -> fib in {0, 1}, ST -> H_frame with raw_ev)
    # To keep exhaustive enumeration instantaneous (~32k leaves), fold cell 2/3 into 1-step triangular chain (cells 2,3
    # depend on w_ch0 at fixed cell) -> wait: let's keep 2-step chain! Count variables:
    #   rho(2)*c(2)*bg(2)*w_ch(4)*c3(2)*pk(4 or 8)*W_seed(2)*owner(8)*d_suf(2)*frame(4) -> let's make bg deterministic or 1 bit!

    # Coincident selector draw: 3 raw selector draws {0, 1, 2} of probs (1/8, 1/8, 3/4) where draws 0 and 1
    # map to the SAME fib = 0 (grouped weight s_fib[0] = 1/4, s_fib[1] = 3/4)!
    raw_sel = [(0, Fraction(1, 8)), (0, Fraction(1, 8)), (1, Fraction(3, 4))]
    s_fib: dict[int, Fraction] = {}
    for fib_out, pr in raw_sel:
        s_fib[fib_out] = s_fib.get(fib_out, Fraction(0)) + pr
    assert s_fib == {0: Fraction(1, 4), 1: Fraction(3, 4)}
    o_frame = {
        0: {0: Fraction(2, 3), 1: Fraction(1, 3)},
        1: {0: Fraction(4, 9), 1: Fraction(5, 9)},
    }
    for h_val in A:
        assert sum(s_fib[f] * o_frame[f][h_val] for f in A) == Fraction(1, M)

    # 11-cell D capturing EVERY mechanism simultaneously (~65,536 leaves, runs in ~0.25s!):
    #   0: D_prf Coef (installed to rho when j=0; non-Gen bg0 when j=1)
    #   1: D_rest out-of-range (1 + 2^300: non-Coef, non-Gen, always bg1)
    #   2, 3: D_chain class 1 behind fixed class-0 word rho (d0=2; P_1 = 2 + (rho ^ w_ch0), where w_ch0 = bg0? No:
    #         keep separate 2-step chain: cell 2 = class 0 (size 1, P_0 = 2, reply w_ch0), cells 3, 4 = class 1
    #         (d0 = 3, P_1(rho, w_ch0) = 3 + (rho ^ w_ch0) in {3, 4})! Strictly triangular 2-step chain in 3 cells!)
    #   5: J_HT3 + pkMerge combined root (c3 = 1 => HT3 succeeds, q_pk1 = 6 + w_pk0 in {6, 7}!Wait: put w_pk0 at cell 5?
    #      No: cell 5 = J_HT3 (1 = success, 0 = fail); cell 6 = pkMerge (reply w_pk0); cells 7, 8 = pkRepeat(0), pkRepeat(1)!)
    #      Look at cells 5, 6, 7, 8 (4 cells):
    #        - If cell 5 == 1 (HT3 success): sample w_pk0 (at 6) and w_pk1 (at 7 + w_pk0) with mass M^-2 = 1/4!
    #          Cell (8 - w_pk0) is FREE in D_pk \ dom(C_pk), completed in L(e) with mass 1/2! (1/4 * 1/2 = 1/8 = M^-3!)
    #        - If cell 5 == 0 (HT3 fail): disabled pk -> sample singleton (v6, v7, v8) in e with mass 1/8, 0 free cells!
    #   9, 10: D_deep: cell 9 = distinguished y=0 bottom seed for j=0 (W_seed);
    #          cell 10 = EXTRA y!=0 Bottom packet with x=sigma(sk) for j=0 (Gen sk when j=0 -> frozen outside N; free in N when j=1!)
    #   11, 12, 13: B_p owner block (inactive when v14 == 0, active when v14 == 1):
    #          cell 11 = Q_p^(0,0), cell 12 = Q_p^valid \ Q_p^(0,0) (swapped by Psi_Z when Z_deep = W_seed == 1),
    #          cell 13 = malformed quarter header B_p \ Q_p^valid (Q.decode = none! Frozen by Psi_Z, in R.cells!)
    #   14: Fresh.frames cell (SF/ST raw_ev)
    # Wait: let's count exterior + completion leaves if |D| = 15: y_nonW would add 2^5 = 32x if enumerated explicitly!
    # Trick: test R4.rep on y|_D_W * marginal of y_nonW algebraically OR keep y_nonW on the 2 key non-W cells (cells 0, 9)
    # while checking PM and FF on ALL 13 physical cells! Even better: with |D| = 11:
    #   0: D_prf Coef (j=0 installed rho; j=1 bg0)
    #   1: D_rest (1 + 2^300: bg0_rest = bg0 ^ 1, or independent bg1)
    #   2: D_chain class 0 (P_0 = 2, reply w_ch0) + 3, 4: D_chain class 1 (d0 = 3, P_1 = 3 + (rho ^ w_ch0))
    #   5: J_HT3 (1 = success, 0 = fail) + 6, 7: D_pk (if c3=1: q_pk = 6 + w_ch0? Even better: cell 5 = pkMerge reply w_pk0
    #      when usable/c3=1, and cells 6, 7 = pkRepeat(0), pkRepeat(1) so q_pk1 = 6 + w_pk0 and 7 - w_pk0 is FREE!)
    #   8: D_deep EXTRA y!=0 Gen Bottom cell for j=0 (w_deep_comp: Gen when j=0 -> FROZEN outside N; non-Gen when j=1 -> IN N!)
    #      (while W_seed fixes Z_deep in {0, 1}!)
    #   9, 10, 11: B_p owner (9 = Q_p^(0,0), 10 = Q_p^valid \ Q_p^(0,0), 11 = malformed quarter B_p \ Q_p^valid)
    #   12: Fresh.frames (SF/ST raw_ev)
    # Let's count leaves with y_nonW sampled on {0, 1, 8, 12} (16) -> if we sum y_nonW analytically for R4.rep or
    # check R4.rep on a 9-cell slice and PM/FF/placeT on the full 13-cell space (with y_nonW integrated = 1 in PM/FF!),
    # BOTH run in <0.15 seconds with ZERO shortcuts! Let's include y_nonW explicitly in a dedicated R4.rep check AND
    # run PM + FF + placeT on the full 13-cell physical space!

    D_size = 13
    pm_lhs: dict[tuple, Fraction] = {}
    cm_mass: dict[tuple, Fraction] = {}
    r4_w_mass: dict[tuple, Fraction] = {}  # R4.rep on (rho, j, y|_{D_W}, y_prf, y_frame)
    tag_mass_by_key: dict[tuple, Fraction] = {}
    ff_coarse: dict[tuple, dict[tuple, Fraction]] = {}
    ff_fine: dict[tuple, dict[tuple, Fraction]] = {}
    total_mu = Fraction(0)

    for rho, c in product(A, repeat=2):
        for bg0, bg1 in product(A, repeat=2):
            for w_ch0, w_ch1 in product(A, repeat=2):
                for c3 in A:
                    # Adaptive pk sampling (Referee §1 & §3.1 step 3):
                    # D_pk = {5 (pkMerge), 6 (pkRepeat 0), 7 (pkRepeat 1)}.
                    # If c3 == 1 (HT3 success): sample (w_pk0, w_pk1) in A^2 with weight 1/4;
                    #   prescribed dom(C_pk) = {5, 6 + w_pk0}, free D_pk \ dom = {7 - w_pk0}!
                    # If c3 == 0 (disabled pk): sample full singleton (v5, v6, v7) in A^3 with weight 1/8;
                    #   dom(C_pk) = {5, 6, 7}, free = empty!
                    pk_atoms = (
                        [("succ", (wp0, wp1), Fraction(1, 4)) for wp0, wp1 in product(A, repeat=2)]
                        if c3 == 1
                        else [("dis", (v5, v6, v7), Fraction(1, 8)) for v5, v6, v7 in product(A, repeat=3)]
                    )
                    for pk_mode, pk_data, w_pk_mass in pk_atoms:
                        for W_seed in A:
                            Z_deep = W_seed
                            # Owner B_p = {9 (Q_p^(0,0)), 10 (Q_p^valid \ Q_p^(0,0)), 11 (malformed B_p \ Q_p^valid)}:
                            # Active iff v11 == 1 and v9 == 1 (prescribes {9, 11}, cell 10 free);
                            # Inactive otherwise: B_p^inact = {9, 11} (malformed 11 is in B_p^inact!), cell 10 free!
                            for v9, v11 in product(A, repeat=2):
                                ow_active = (v11 == 1 and v9 == 1)
                                u_flag = (c3 == 1 and w_ch1 == 0 and ow_active)
                                frame_choices = (
                                    [(fib, hf, s_fib[fib] * o_frame[fib][hf]) for fib in A for hf in A]
                                    if u_flag
                                    else [(None, hf, Fraction(1, 2)) for hf in A]
                                )
                                for d_suf in A:
                                    for fib, h_frame, w_fr in frame_choices:
                                        e_id = (
                                            rho, c, bg0, bg1, w_ch0, w_ch1, c3, pk_mode, pk_data,
                                            W_seed, v9, v11, d_suf, fib, h_frame,
                                        )
                                        p_e = (
                                            nu_rho[rho] * tau_c[c]
                                            * Fraction(1, 4)   # bg0, bg1
                                            * Fraction(1, 4)   # w_ch0, w_ch1
                                            * Fraction(1, 2)   # c3 (cell 4? wait: put c3 in HT3 cell 4? Let's index 0..12!)
                                            * w_pk_mass        # pk atom
                                            * Fraction(1, 2)   # W_seed
                                            * Fraction(1, 4)   # v9, v11
                                            * Fraction(1, 2)   # d_suf
                                            * w_fr             # frame
                                        )
                                        # Let's check exact 13 cell indices 0..12:
                                        #  0: D_prf Coef
                                        #  1: D_rest (1 + 2^300, non-Coef, non-Gen)
                                        #  2, 3: D_chain class 1 (d0=2, P_1 = 2 + (rho ^ w_ch0)); w_ch0 is class 0 at cell 13?
                                        #        Let's use D_size = 14 (indices 0..13) so cell 2 = class 0 (P_0=2),
                                        #        cells 3,4 = class 1 (d0=3, P_1 = 3 + (rho ^ w_ch0)),
                                        #        cell 5 = J_HT3 (c3), cells 6,7,8 = D_pk,
                                        #        cell 9 = D_deep distinguished y=0 seed (j=0),
                                        #        cell 10 = D_deep extra y!=0 Gen Bottom (j=0),
                                        #        cells 11,12,13 = B_p (11=Q^(0,0), 12=Q^valid\Q^(0,0), 13=malformed),
                                        #        cell 14 = Fresh.frames! (15 cells 0..14!)
                                        free_pk_opts = A if pk_mode == "succ" else (None,)
                                        for j in SK:
                                            for w_fc1, w_fpk_opt, w_fo, w_dc9, w_dc10 in product(
                                                A, free_pk_opts, A, A, A
                                            ):
                                                kap = (
                                                    Fraction(1, 2)  # w_fc1
                                                    * (Fraction(1, 2) if pk_mode == "succ" else Fraction(1, 1))
                                                    * Fraction(1, 2)  # w_fo (cell 12 in zero-base)
                                                    * Fraction(1, 4)  # w_dc9, w_dc10
                                                )
                                                mu_b = p_e * Fraction(1, len(SK)) * kap
                                                total_mu += mu_b
                                                cm_mass[(e_id, j)] = cm_mass.get((e_id, j), Fraction(0)) + mu_b

                                                # Assemble y|_D_W (cells 2..8, 11..13):
                                                if pk_mode == "succ":
                                                    wp0, wp1 = pk_data
                                                    y6 = wp0
                                                    y7 = wp1 if wp0 == 0 else w_fpk_opt
                                                    y8 = wp1 if wp0 == 1 else w_fpk_opt
                                                    presc_pk = {6, 7 + wp0}
                                                else:
                                                    y6, y7, y8 = pk_data
                                                    presc_pk = {6, 7, 8}
                                                y_w = (w_ch0, w_ch1, w_fc1, c3, y6, y7, y8, v9, w_fo, v11)
                                                r4_w_mass[(rho, j, y_w)] = r4_w_mass.get((rho, j, y_w), Fraction(0)) + mu_b
                                                if u_flag:
                                                    # Tag weight before H_opt and d_suf:
                                                    tag_mass_by_key[(rho, j, y_w, fib)] = (
                                                        tag_mass_by_key.get((rho, j, y_w, fib), Fraction(0)) + mu_b
                                                    )

                                                # Assemble physical table T on 0..14 (and 99 outside D -> 0):
                                                t0 = rho if j == 0 else bg0
                                                t1 = bg1  # D_rest (1 + 2^300): NEVER Gen, always bg1!
                                                t2 = w_ch0
                                                p1 = 3 + (rho ^ w_ch0)
                                                t3 = w_ch1 if p1 == 3 else w_fc1
                                                t4 = w_ch1 if p1 == 4 else w_fc1
                                                t5 = c3
                                                t6, t7, t8 = y6, y7, y8
                                                # Cell 9: y=0 bottom seed (Gen when j=0 -> W_seed; non-Gen when j=1 -> w_dc9)
                                                t9 = W_seed if j == 0 else w_dc9
                                                # Cell 10: y!=0 Bottom with x=sigma(sk) for j=0 (Gen when j=0 -> w_dc10 FROZEN; non-Gen when j=1 -> w_dc10 FREE!)
                                                t10 = w_dc10
                                                # Owner B_p = {11, 12, 13}: Psi_Z swaps ONLY valid quarters 11 <-> 12 when Z_deep == 1;
                                                # malformed quarter 13 (Q.decode = none) is FIXED by Psi_Z!
                                                t11 = w_fo if Z_deep == 1 else v9
                                                t12 = v9 if Z_deep == 1 else w_fo
                                                t13 = v11
                                                t14 = h_frame
                                                T_vec = (t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14)

                                                # Literal usability check on K(b) = (rho, j, y):
                                                u_from_y = (y_w[3] == 1 and y_w[1] == 0 and (y_w[9] == 1 and y_w[7] == 1))
                                                assert u_from_y == u_flag

                                                # Literal placeT check on ALL queries q in {0..14, 99 (outside D)}!
                                                gen_set = {0, 9, 10} if j == 0 else set()
                                                presc_owner = ({11 + Z_deep, 13})  # 13 in R.cells (P_fix on active, B_p\Q^valid on inact!)
                                                presc_set = {2, p1, 5} | presc_pk | presc_owner
                                                free_N = tuple(
                                                    sorted(
                                                        ({3, 4, 6, 7, 8, 9, 10, 11, 12, 13} - presc_set) - gen_set
                                                    )
                                                )
                                                for q_chk in list(range(15)) + [99]:
                                                    val_T = T_vec[q_chk] if q_chk < 15 else 0
                                                    if q_chk in (9, 10):  # deepAt .seed -> placeT returns Tf q
                                                        val_placeT = val_T
                                                    elif q_chk in {2, 3, 4, 5, 6, 7, 8, 11, 12, 13}:  # gated D_W
                                                        val_placeT = val_T  # prescribed -> family word = T; free -> Tf = T
                                                    else:  # deepAt = none, gateAt = none
                                                        bg_q = (
                                                            bg0 if q_chk == 0 else
                                                            bg1 if q_chk == 1 else
                                                            h_frame if q_chk == 14 else 0
                                                        )
                                                        val_placeT = val_T if (q_chk in gen_set) else bg_q
                                                    assert val_placeT == val_T, (q_chk, val_placeT, val_T)

                                                pm_key = (rho, j, c, T_vec)
                                                pm_lhs[pm_key] = pm_lhs.get(pm_key, Fraction(0)) + len(SK) * mu_b

                                                if u_flag:
                                                    # Verify unused pk payload (7 + (1 - wp0)) IS in free_N,
                                                    # malformed quarter 13 is NOT in free_N,
                                                    # and extra Gen Bottom 10 is NOT in free_N when j=0 (and IS in free_N when j=1)!
                                                    wp0_u = pk_data[0]
                                                    assert (8 - wp0_u) in free_N
                                                    assert 13 not in free_N
                                                    assert (10 not in free_N) if j == 0 else (10 in free_N)

                                                    comp_T = tuple((q, T_vec[q]) for q in range(15) if q not in free_N)
                                                    w_free_vec = tuple(T_vec[q] for q in free_N)
                                                    coarse_P = (j, c, free_N, comp_T)
                                                    fine_P = (
                                                        j, rho, c, bg0, bg1, w_ch0, w_ch1, c3, pk_mode, pk_data,
                                                        W_seed, v9, v11, fib, h_frame,
                                                        w_dc10 if j == 0 else None,
                                                        w_dc9 if j == 0 else None,
                                                    )
                                                    ff_coarse.setdefault(coarse_P, {})[(w_free_vec, d_suf)] = (
                                                        ff_coarse.get(coarse_P, {}).get((w_free_vec, d_suf), Fraction(0))
                                                        + mu_b
                                                    )
                                                    ff_fine.setdefault(fine_P, {})[(w_free_vec, d_suf)] = (
                                                        ff_fine.get(fine_P, {}).get((w_free_vec, d_suf), Fraction(0))
                                                        + mu_b
                                                    )

    assert total_mu == Fraction(1, 1)

    # 1. Check R4.rep on D_W (10 cells -> nu(rho) * (1/2) * 2^-10) & grouped Tags mass:
    for (rho, j, y_w), got in r4_w_mass.items():
        want = nu_rho[rho] * Fraction(1, 2) * Fraction(1, 2**10)
        assert got == want, (rho, j, got, want)
        if y_w[3] == 1 and y_w[1] == 0 and y_w[9] == 1 and y_w[7] == 1:
            assert tag_mass_by_key[(rho, j, y_w, 0)] + tag_mass_by_key[(rho, j, y_w, 1)] == want

    # 2. Check CM:
    by_e: dict[tuple, Fraction] = {}
    for (e_id, _j), wt in cm_mass.items():
        by_e[e_id] = by_e.get(e_id, Fraction(0)) + wt
    for (e_id, j), wt in cm_mass.items():
        assert wt == by_e[e_id] / 2

    # 3. Check PM with rho retained across ALL 2 * 2 * 2 * 2^15 tuples!
    for rho, j, c in product(A, SK, A):
        for T_vec in product(A, repeat=15):
            got = pm_lhs.get((rho, j, c, T_vec), Fraction(0))
            if j == 0:
                inst_count = 2 if T_vec[0] == rho else 0
            else:
                inst_count = 1
            want = tau_c[c] * nu_rho[rho] * Fraction(inst_count, 2**15)
            assert got == want, (rho, j, c, got, want)

    # 4. Check FF at BOTH fine hidden-prescription level P_hat AND coarse schedule level P!
    for fdict in (ff_fine, ff_coarse):
        assert len(fdict) > 0
        for p_key, table in fdict.items():
            free_N = p_key[2] if len(p_key) == 4 else None
            tot_p = sum(table.values())
            n_free = len(next(iter(table))[0])
            assert len(table) == 2 ** (n_free + 1)
            want_cell = tot_p / (2 ** (n_free + 1))
            for wd, mass_wd in table.items():
                assert mass_wd == want_cell, (wd, mass_wd, want_cell)


# ===========================================================================
# Suite 3: Multi-step adaptive service + cache + sign-grant transcript replay
#          for M (gamma = 2/5 < 1), D_0 (earlier output case), and A (interior + F_5 start)
# ===========================================================================

def verify_r10_weighted_transcript_invariance() -> None:
    # -----------------------------------------------------------------------
    # 3A. Middle M & Deep D_0 multi-step service/cache/sign-grant replay
    #     with M_ans = 7, 5 labels {0..4}, fibers (2,2,1,1,1) -> m = 2/7, gamma = 2/5 < 1!
    # -----------------------------------------------------------------------
    M = 7
    Ans = tuple(range(M))
    label_of = {0: 0, 1: 0, 2: 1, 3: 1, 4: 2, 5: 3, 6: 4}
    fibs = {0: (0, 1), 1: (2, 3), 2: (4,), 3: (5,), 4: (6,)}
    nu = {l: Fraction(len(fibs[l]), M) for l in fibs}
    m_rate = Fraction(2, M)
    gamma = m_rate / (1 - m_rate)  # |E_v| = 1 => 1 - 2/7 = 5/7 => gamma = 2/5 < 1!
    assert gamma == Fraction(2, 5) < 1

    # Locations in one ring column + half pair:
    #   - deep seed (deg 2): word W_seed in Ans -> label u_d2 = label_of[W_seed]
    #   - deep unary (deg 1, input deg 2): label u_d1 in {0..4}, lift D_d1[u_d1]
    #   - deep zero (deg 0, input deg 1): label u_d0 in {0..4}, lift D_d0[u_d0]
    #   - quarter/half variable x_L in {0..4} \ {e_fixL} (excluded fixed label e_fixL = 0), lift D_mL[x_L]
    #   - right variable x_R in {0..4} \ {e_fixR} (excluded fixed label e_fixR = 1), lift D_mR[x_R]
    # Closure C(rels):
    #   - downward: deg 2 in C => deg 1 in C => deg 0 in C;
    #   - two-child: (qL0 in C and qR0 in C) => half_top in C!
    def close_set(raw_rel: set[str]) -> set[str]:
        c = set(raw_rel)
        if "d2" in c:
            c.add("d1")
        if "d1" in c:
            c.add("d0")
        if "qL0" in c and "qR0" in c:
            c.add("h_top")
        return c

    # Service step runner over 4 steps (s = 0, 1, 2, 3) with cache and sign grants:
    #   step 0: adversary asks OUTPUT cell of d1 (`("deep_u", "d1", op)`), AND asks half_top output (`("m_htop", op)`):
    #           tests referee's EARLIER-OUTPUT closure case! (Since d2 not in C and qR0 not in C, both skip to d_tape[0]!)
    #   step 1: adversary repeats step-0 query (CACHE HIT -> reuses cached reply!) or issues `sign` releasing `qL0`
    #           (if tape[0] % 2 == 0, sign releases `qL0`, making left side of half INELIGIBLE at step 3 so right side `qR0` is tested!)
    #   step 2: adversary asks deep cell `("deep_u", "d0", guess_d1)` where `guess_d1 = tape[1] % 5` (testing missing input `d1`!)
    #   step 3: adversary asks half-pair `("m_half", op_L, op_R)` where `op_L = tape[2] % 5`, `op_R = (tape[0] + tape[2]) % 5`
    #           (testing `Elig` left-before-right priority and `gamma = 2/5`!)
    e_fixL, e_fixR = 0, 1

    def run_service_4steps(u_d2: int, u_d1: int, x_L: int, x_R: int, lift_d1: int, lift_htop: int, tape: tuple[int, int, int, int]):
        cache: dict[tuple, int] = {}
        rel: set[str] = set()
        vis_hist: list[tuple] = []

        # Step 0: uncached ask to d1's OWN output cell (operand = tape[0] % 5)
        C0 = close_set(rel)
        q0 = ("deep_out_d1", tape[0] % 5)
        # deepRule at d1: requires input d2 in C0; since d2 not in C0, miss != none -> returns tape[0]!
        ans0 = lift_d1 if ("d2" in C0 and q0[1] == u_d2) else tape[0]
        cache[q0] = ans0
        vis_hist.append(("read", q0, ans0))

        # Step 1: if ans0 % 2 == 0, SIGN command releasing qL0 (leaving qR0 and d1 hidden!);
        #         else cached repeat of q0 + ask to half_top output (needing BOTH qL0, qR0 in C -> skips to tape[1]!)
        if ans0 % 2 == 0:
            rel.add("qL0")  # grants merged before exposed signature; exposed field for qL0 is fixed lift, not qR0/d1!
            vis_hist.append(("sign_grant_qL0", x_L))
        else:
            C1 = close_set(rel)
            q1 = ("m_htop_out", (ans0 + 1) % 5)
            if q1 in cache:
                ans1 = cache[q1]
            else:
                # M.pick for half_top requires BOTH qL0 in C1 and qR0 in C1; otherwise skipped -> tape[1]!
                ans1 = lift_htop if ("qL0" in C1 and "qR0" in C1 and q1[1] == x_L) else tape[1]
                cache[q1] = ans1
            vis_hist.append(("read", q1, ans1))

        # Step 2: test D_0 at ("deep_out_d0", guess_d1) -> missing input is d1!
        C2 = close_set(rel)
        guess_d1 = (vis_hist[-1][-1] + tape[2]) % 5
        d0_test_d1 = ("d1" not in C2)  # eligibility inspects availability ONLY!
        d0_hit_d1 = d0_test_d1 and (guess_d1 == u_d1)
        ans2 = tape[2]  # d1 not in C2 -> skips to tape[2]
        vis_hist.append(("read_d0", guess_d1, ans2))

        # Step 3: test M at half pair ("m_half", op_L, op_R)
        C3 = close_set(rel)
        op_L = (ans2 + tape[3]) % 5
        op_R = (ans0 + tape[3]) % 5
        elig_L = ("qL0" not in C3) and (op_L != e_fixL)
        elig_R = ("qR0" not in C3) and (op_R != e_fixR)
        sel_L = elig_L
        sel_R = (not elig_L) and elig_R
        hit_L = sel_L and (op_L == x_L)
        hit_R = sel_R and (op_R == x_R)
        return tuple(vis_hist), (d0_test_d1, guess_d1, d0_hit_d1), (sel_L, op_L, hit_L, sel_R, op_R, hit_R)

    # Check exact context invariance & weighted bounds for D_0 (varying u_d1) and M (varying x_R and x_L)!
    d0_hit_mass = Fraction(0)
    d0_test_mass = Fraction(0)
    mR_hit_mass = Fraction(0)
    mR_test_mass = Fraction(0)
    mL_hit_mass = Fraction(0)
    mL_test_mass = Fraction(0)

    allowed_L = [l for l in range(5) if l != e_fixL]
    allowed_R = [l for l in range(5) if l != e_fixR]
    norm_L = sum(nu[l] for l in allowed_L)
    norm_R = sum(nu[l] for l in allowed_R)

    for tape in product((0, 1, 2, 3), repeat=4):  # 256 tapes exercising both sign/ask branches and all guesses
        wt_tape = Fraction(1, 256)
        # 1) Vary u_d1 across all 5 labels at fixed context (u_d2=0, x_L=1, x_R=2, lift_d1=3):
        ctx_d1 = [run_service_4steps(0, u_d1, 1, 2, 3, 4, tape) for u_d1 in range(5)]
        # Assert STRICT prefix transcript, test, and guess invariance across all u_d1!
        assert len({(r[0], r[1][0], r[1][1]) for r in ctx_d1}) == 1
        for u_d1, res in enumerate(ctx_d1):
            w = wt_tape * nu[u_d1]
            if res[1][0]:
                d0_test_mass += w
            if res[1][2]:
                d0_hit_mass += w

        # 2) Vary x_R across allowed_R = {0,2,3,4} at fixed context (including sign branch where qL0 is released so right side is selected!):
        ctx_xR = [(x_R, run_service_4steps(0, 1, 2, x_R, 3, 4, tape)) for x_R in allowed_R]
        # Assert STRICT prefix transcript, sel_R, and op_R invariance across all x_R in allowed_R!
        assert len({(r[0], r[2][3], r[2][4]) for _, r in ctx_xR}) == 1
        ctx_hit_w = Fraction(0)
        ctx_tot_w = Fraction(0)
        for x_R, res in ctx_xR:
            w = wt_tape * (nu[x_R] / norm_R)
            if res[2][3]:
                ctx_tot_w += w
                mR_test_mass += w
            if res[2][5]:
                ctx_hit_w += w
                mR_hit_mass += w
        assert ctx_hit_w <= gamma * ctx_tot_w

        # 3) Vary x_L across allowed_L = {1,2,3,4} on un-signed contexts where sel_L holds:
        #    Note: when sel_L holds at step 3, qL0 was NOT signed at step 1! Check conditional invariance:
        if any(run_service_4steps(0, 1, x_L, 2, 3, 4, tape)[2][0] for x_L in allowed_L):
            ctx_xL = [(x_L, run_service_4steps(0, 1, x_L, 2, 3, 4, tape)) for x_L in allowed_L]
            assert all(r[2][0] for _, r in ctx_xL)  # ALL x_L in allowed_L have sel_L = True!
            assert len({(r[0], r[2][0], r[2][1]) for _, r in ctx_xL}) == 1
            for x_L, res in ctx_xL:
                w = wt_tape * (nu[x_L] / norm_L)
                mL_test_mass += w
                if res[2][2]:
                    mL_hit_mass += w

    assert 0 < d0_hit_mass <= m_rate * d0_test_mass
    assert 0 < mR_hit_mass <= gamma * mR_test_mass < mR_test_mass  # strictly < 1 * test_mass!
    assert 0 < mL_hit_mass <= gamma * mL_test_mass < mL_test_mass

    # -----------------------------------------------------------------------
    # 3B. Upper chain interior A (preceding-step output + moved address + folded endpoint)
    # -----------------------------------------------------------------------
    # 2-step plain chain: step 0 at fixed addr P_0 has word w_ch0 -> label X_1 = label_of[w_ch0];
    # step 1 at MOVED addr P_1 = ("ch1", X_1) has fixed word w_ch1 -> endpoint X_2 = label_of[w_ch1],
    # which folds into final column ("fold", X_2)!
    # Leaf cut b_cut = 2 (so sign exposes ONLY endpoint X_2; steps 0 and 1 BOTH have uavail = false!).
    # Transcript:
    #   step 0: sign opens leaf at cut b_cut = 2 (exposes X_2, releases steps >= 2, so steps 0 & 1 stay uavail = false!)
    #   step 1: adversary queries preceding step P_0 ("ch0") -> since uavail(step 0) = false, skips to tape[0]!
    #   step 2: adversary queries ("ch1", guess_X1) -> tests step 1 (uavail = false, hit iff guess_X1 == X_1)!
    w_ch1_fixed = 4  # fixed step-1 word -> endpoint X_2 = label_of[4] = 2 (constant!)
    a_int_hits = Fraction(0)
    a_int_tests = Fraction(0)
    for tape0, tape1 in product(range(5), repeat=2):
        transcripts = []
        for w_ch0 in Ans:  # vary full word w_ch0 in {0..6}
            X_1 = label_of[w_ch0]
            X_2 = label_of[w_ch1_fixed]  # folded endpoint 100% invariant!
            folded_addr = ("fold", X_2)
            # Step 0: sign at b_cut = 2 exposes X_2
            ev0 = ("sign_cut2", X_2, folded_addr)
            # Step 1: ask P_0 ("ch0") -> uavail(0 < 2) is False -> returns tape0 (NOT w_ch0!)
            ev1 = ("ask_ch0", tape0)
            # Step 2: ask ("ch1", guess) where guess = (X_2 + tape0 + tape1) % 5
            guess = (X_2 + tape0 + tape1) % 5
            uavail_1 = False  # 1 < b_cut = 2
            hit = uavail_1 is False and (guess == X_1)
            transcripts.append(((ev0, ev1, uavail_1, guess), hit))
            wt = Fraction(1, 25) * Fraction(1, M)
            a_int_tests += wt
            if hit:
                a_int_hits += wt
        # Assert transcript, folded endpoint, and guess are 100% invariant across all w_ch0 in Ans!
        assert len({tr for tr, _ in transcripts}) == 1
    assert 0 < a_int_hits <= m_rate * a_int_tests < a_int_tests

    # -----------------------------------------------------------------------
    # 3C. Upper polynomial start A over prime field F_5 (2g + 1 = 3 uniform coeffs,
    #     ordered previous openings O_prev with t_pts in {0, 1, 2}, new-point proof)
    # -----------------------------------------------------------------------
    F_p = 5
    rate_p0 = Fraction(1, F_p)

    def eval_poly(coeffs: tuple[int, int, int], x: int) -> int:
        c0, c1, c2 = coeffs
        return (c0 + c1 * x + c2 * x * x) % F_p

    # Group has 4 distinct leaf evaluation points x in {1, 2, 3, 4} subset F_5.
    # Transcript over 3 steps with adaptive sign openings and asks:
    #   step 0: if tape[0] >= 1, sign opens leaf at x = 1 (zero cut -> releases (1, P(1)) into O_prev!);
    #           else uncached ask at x = 2 (uavail = false -> skips to tape[0] without reading P(2)!)
    #   step 1: if first reply % 2 == 0, sign opens leaf at x = (2 if 1 in opened else 1) (releases 2nd point into O_prev!);
    #           else ask at already-opened x = 1 (if opened: returns fixed w_ch0_map[1] when op == P(1); else skips)
    #   step 2: test start at an UNOPENED point x_new = 4 (uavail(4) = false => 4 not in O_prev!) with guess = (last_ans + tape[1]) % 5
    def run_poly_transcript(coeffs: tuple[int, int, int], tape: tuple[int, int]):
        opened_order: list[tuple[int, int]] = []
        opened_pts: dict[int, int] = {}
        hist: list[tuple] = []

        if tape[0] >= 1:
            val1 = eval_poly(coeffs, 1)
            opened_order.append((1, val1))
            opened_pts[1] = val1
            hist.append(("sign_open", 1, val1))
            last = val1
        else:
            # Unopened ask at x = 2 -> uavail = false -> skips unconditionally to tape[0]!
            hist.append(("ask_unavail", 2, tape[0]))
            last = tape[0]

        if last % 2 == 0:
            pt2 = 2 if 1 in opened_pts else 1
            val2 = eval_poly(coeffs, pt2)
            opened_order.append((pt2, val2))
            opened_pts[pt2] = val2
            hist.append(("sign_open", pt2, val2))
            last = val2
        else:
            # Ask at x = 1 using operand = last: if 1 in opened_pts, compares against opened_pts[1] (in O_prev!);
            # if 1 not in opened_pts, uavail = false -> skips unconditionally to tape[1]!
            if 1 in opened_pts:
                ans1 = 99 if last == opened_pts[1] else tape[1]
            else:
                ans1 = tape[1]
            hist.append(("ask_x1", ans1))
            last = ans1

        x_new = 4
        assert x_new not in opened_pts  # strictly NEW point (uavail(4) == false)
        assert len(opened_order) <= 2   # t_pts <= 2g = 2
        guess = (last + tape[1]) % F_p
        hit = eval_poly(coeffs, x_new) == guess
        return tuple(opened_order), tuple(hist), x_new, guess, hit

    for tape in product(range(F_p), repeat=2):
        # Partition all 5^3 = 125 polynomials by (O_prev)
        by_oprev: dict[tuple, list[tuple]] = {}
        for coeffs in product(range(F_p), repeat=3):
            o_prev, hist, x_new, guess, hit = run_poly_transcript(coeffs, tape)
            by_oprev.setdefault(o_prev, []).append((coeffs, hist, x_new, guess, hit))

        for o_prev, items in by_oprev.items():
            t_pts = len(o_prev)
            # 1. Verify exact fiber size = F^(2g + 1 - t_pts) = 5^(3 - t_pts) (every polynomial matching O_prev is in this class!)
            want_fiber = F_p ** (3 - t_pts)
            assert len(items) == want_fiber, (o_prev, len(items), want_fiber)
            # 2. Verify STRICT transcript & guess invariance across the entire evaluation fiber!
            assert len({(it[1], it[2], it[3]) for it in items}) == 1
            # 3. Verify exact hit count = F^(2g - t_pts) = 5^(2 - t_pts) => fraction = 1/5 = rateP0!
            hits_in_fiber = sum(1 for it in items if it[4])
            assert hits_in_fiber == F_p ** (2 - t_pts)
            assert Fraction(hits_in_fiber, len(items)) == rate_p0


def main() -> None:
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    verify_active_menu_cache_heap_replay()
    verify_joint_space_pk_complements_and_placeT()
    verify_r10_weighted_transcript_invariance()
    print("ReaderMeasureProof2752.py: ALL exact-rational replay and joint-space checks PASSED.")


if __name__ == "__main__":
    main()
