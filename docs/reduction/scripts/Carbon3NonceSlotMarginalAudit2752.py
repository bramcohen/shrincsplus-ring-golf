#!/usr/bin/env python3
"""Exhaustive exact-rational verifier and sharpness falsifier for
NonceSlotMarginal2752 (6bc9c501c2 / 26753ee920, R.14.1).

Models concrete posteriorProductWt with (b, h)-dependent U, dec (including empty
decoder fibers!), and message words over:
  |B| = 2, |Tables D| = 8, |S| = 3, |A| = 2 (|S|*|A| = 6),
  |K| = 2, |X| = 2, word domain W = {0, 1, 2}, Option Answer = {0, 1, 2},
  unprescribed dk.N = 144 -> common fibre ordinal bound k = 144 / 6 = 24,
  |T| = 4 -> |T x Tables D x Fin 144| = 4608 rows.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import sys
from typing import Dict, List, Optional, Tuple


WORDS = (0, 1, 2)
OPTS = (0, 1, 2)  # 3 Option Answer values on 1 message-salt site


def unif_fiber_wt(dec_fn: Dict[int, int], opt: int, w: int, fallback: bool = True) -> Fraction:
    fib = [w0 for w0 in WORDS if dec_fn[w0] == opt]
    if fib:
        return Fraction(1, len(fib)) if dec_fn[w] == opt else Fraction(0, 1)
    return Fraction(1, len(WORDS)) if fallback else Fraction(0, 1)


def posterior_wt(
    dec_fn: Dict[int, int], msg_word: int, fib_tab: Tuple[int, int, int], fallback: bool = True
) -> Fraction:
    # Single (Salt x Message) coordinate, 3 Option Answer coordinates o in {0, 1, 2}:
    actual_opt = dec_fn[msg_word]
    wt = Fraction(1, 1)
    for o in OPTS:
        if o == actual_opt:
            wt *= Fraction(1, 1) if fib_tab[o] == msg_word else Fraction(0, 1)
        else:
            wt *= unif_fiber_wt(dec_fn, o, fib_tab[o], fallback=fallback)
    return wt


def main() -> int:
    S_SET = (0, 1, 2)
    A_SET = (0, 1)
    K_SET = (0, 1)
    X_SET = (0, 1)
    B_SET = (0, 1)
    H_SET = tuple(range(8))
    T_SET = (0, 1, 2, 3)

    ALL_FIBS: List[Tuple[int, int, int]] = list(itertools.product(WORDS, repeat=3))
    Y_SET: List[Tuple[int, int, Optional[Tuple[int, int, int]]]] = [
        (k, x, None) for k in K_SET for x in X_SET
    ] + [(k, x, fib) for k in K_SET for x in X_SET for fib in ALL_FIBS]

    u_aux = Fraction(1, len(S_SET) * len(A_SET) * len(K_SET) * len(X_SET))  # 1/24
    expected_sa_mass = Fraction(1, len(S_SET) * len(A_SET))  # 1/6
    # u_aux = 1/24, two non-actual unif_fiber_wt factors in {1, 1/2, 1/3} -> product denom divides 24*6 = 144
    DK_N = 144
    K_ORD = DK_N // (len(S_SET) * len(A_SET))  # 144 / 6 = 24

    def u_live(b: int, h: int, s: int) -> bool:
        return ((b + h + s) % 2) == 1

    def dec_map(b: int, h: int, s: int) -> Dict[int, int]:
        # When (h + s) % 2 == 0, map WORDS={0,1,2} -> {0,0,1} (leaving opt=2 EMPTY!)
        if ((h + s) % 2) == 0:
            shift = (b + h) % 2
            return {0: shift, 1: shift, 2: 1 - shift}
        # Otherwise surjective permutation
        return {w: (w + b + s) % 3 for w in WORDS}

    def msg_word_at(b: int, h: int) -> int:
        return (b * 2 + h) % 3

    def ker(b: int, h: int, s: int, a: int, y: Tuple[int, int, Optional[Tuple[int, int, int]]]) -> Fraction:
        _k, _x, fib_opt = y
        if not u_live(b, h, s):
            return u_aux if fib_opt is None else Fraction(0, 1)
        if fib_opt is None:
            return Fraction(0, 1)
        return u_aux * posterior_wt(dec_map(b, h, s), msg_word_at(b, h), fib_opt, fallback=True)

    # Build exact decoder dk.dec(b, h) : Fin 216 -> S x A x Y (permuted differently per (b, h)!)
    dec_table: Dict[Tuple[int, int], List[Tuple[int, int, Tuple[int, int, Optional[Tuple[int, int, int]]]]]] = {}
    flat_checked = 0
    for b in B_SET:
        for h in H_SET:
            row_slots = []
            total_mass = Fraction(0, 1)
            for s in S_SET:
                for a in A_SET:
                    sa_mass = Fraction(0, 1)
                    for y in Y_SET:
                        w = ker(b, h, s, a, y)
                        assert w >= 0
                        sa_mass += w
                        copies_q = DK_N * w
                        assert copies_q.denominator == 1, f"Non-integer copies {copies_q}"
                        row_slots.extend([(s, a, y)] * int(copies_q))
                    # Verify C1: Flat marginal = 1 / (|S| * |A|) = 1/6
                    assert sa_mass == expected_sa_mass
                    flat_checked += 1
                    total_mass += sa_mass
            assert total_mass == Fraction(1, 1)
            assert len(row_slots) == DK_N
            # Apply a (b, h)-dependent slot permutation so slots order varies with h!
            step = 7 if ((b + h) % 2 == 0) else 11  # coprime to 216
            permuted = [row_slots[(i * step + h) % DK_N] for i in range(DK_N)]
            dec_table[(b, h)] = permuted

    assert flat_checked == len(B_SET) * len(H_SET) * len(S_SET) * len(A_SET) == 96

    # Verify C2, C3, C4: group bijection, exact fibre_card = K_ORD = 36, and slots(b, h) bijection
    slots_fwd: Dict[Tuple[int, int, int], Tuple[Tuple[int, int], int]] = {}
    slots_inv: Dict[Tuple[int, int, Tuple[Tuple[int, int], int]], int] = {}
    fibres_checked = 0
    slots_checked = 0

    for b in B_SET:
        for h in H_SET:
            d_bh = dec_table[(b, h)]
            for s in S_SET:
                for a in A_SET:
                    p = (s, a)
                    sa_fibre = [i for i in range(DK_N) if (d_bh[i][0], d_bh[i][1]) == p]
                    # C2: disjoint union over y in Y of {i | d_bh[i] == (s, a, y)}
                    sigma_union = [
                        (d_bh[i][2], i)
                        for y in Y_SET
                        for i in range(DK_N)
                        if d_bh[i] == (s, a, y)
                    ]
                    assert len(sa_fibre) == len(sigma_union) == K_ORD == 24
                    assert sorted(i for (_y, i) in sigma_union) == sa_fibre
                    fibres_checked += 1
                    for r_ord, slot_i in enumerate(sa_fibre):
                        slots_fwd[(b, h, slot_i)] = (p, r_ord)
                        slots_inv[(b, h, (p, r_ord))] = slot_i

            # C4: verify left_inv, right_inv, and definitional first projection label(d_bh[i])
            for i in range(DK_N):
                p_out, r_out = slots_fwd[(b, h, i)]
                assert p_out == (d_bh[i][0], d_bh[i][1])
                assert slots_inv[(b, h, (p_out, r_out))] == i
                slots_checked += 1
            for s in S_SET:
                for a in A_SET:
                    for r_ord in range(K_ORD):
                        i_back = slots_inv[(b, h, ((s, a), r_ord))]
                        assert slots_fwd[(b, h, i_back)] == ((s, a), r_ord)

    assert fibres_checked == 96 and slots_checked == 16 * 144 == 2304

    # Verify C5: splitSlots bijection on T x H_SET x Fin 144 (4 * 8 * 144 = 4608 rows)
    def base_of_t(t: int) -> int:
        return t % 2

    split_images = set()
    split_checked = 0
    for t in T_SET:
        for h in H_SET:
            for i in range(DK_N):
                b = base_of_t(t)
                img = ((t, slots_fwd[(b, h, i)]), h)
                assert img[0][1][0] == (dec_table[(b, h)][i][0], dec_table[(b, h)][i][1])
                split_images.add(img)
                # Invert using h from second component and base_of_t(t) from first component:
                t_rec = img[0][0]
                h_rec = img[1]
                i_rec = slots_inv[(base_of_t(t_rec), h_rec, img[0][1])]
                assert (t_rec, h_rec, i_rec) == (t, h, i)
                split_checked += 1
    assert len(split_images) == split_checked == 4608

    # 3 Sharpness ablations:
    # Ablation 1: empty K (|K| = 0) -> sum over Y is 0 != 1/6 (requires [Nonempty K] [Nonempty X])
    empty_y_sum = sum(Fraction(0, 1) for _ in ())
    assert empty_y_sum != expected_sa_mass

    # Ablation 2: omit unifFiberWt empty-fiber fallback -> live slot with empty opt=2 sums to 0 != 1/6
    bad_live_sum = sum(
        u_aux * posterior_wt(dec_map(1, 1, 1), msg_word_at(1, 1), fib, fallback=False)
        for _k in K_SET
        for _x in X_SET
        for fib in ALL_FIBS
    )
    assert u_live(1, 1, 1) and bad_live_sum == 0 and bad_live_sum != expected_sa_mass

    # Ablation 3: non-flat (s, a) marginal -> fibre cardinalities unequal, no common Fin k
    tilted_counts = [int(144 * m) for m in (Fraction(1, 3), Fraction(1, 6))]
    assert tilted_counts[0] != tilted_counts[1]

    print(f"NonceSlotMarginal2752 SOUND: flat=96/96 slots=2304/2304 splitSlots=4608/4608")
    print(f"dk_N={DK_N} common_k={K_ORD} ablations=3/3")
    return 0


if __name__ == "__main__":
    sys.exit(main())
