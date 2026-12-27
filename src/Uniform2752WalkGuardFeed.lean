import Uniform2752WalkGuardFoldDom
import Uniform2752WalkGuardSample
import Uniform2752WalkGuardSums

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.2 of the note Uniform2754WorkerThreeWalkGuard: one term of `feed`. For the sample
table `Flow.sample W q a b` and a valid input row `(l-n, i, g+t, F, G+h)`,
`feed ... l i g F G n t h ≤ wsum * (C(q-(l-n)-i, n) 4^n) + mult`, where `mult` is the feed multiplier
(`feed_le`). The multiplier is at most the degree-`t` coefficient of
`(1+4X)^(G+h) (1+2X)^(g+t-G-h)` (`feed_mult_le`, one term of the convolution), so
`mult * coeff_{n-t}` is at most the degree-`n` coefficient of the product, which `fold_dom` bounds;
the ceiling of the sample costs one more `mult`. -/
namespace WarmCore.Intake.Light
open Polynomial WarmCore.Token

theorem coeff_two_pow (N n : ℕ) : ((1 + 2 * X : ℕ[X]) ^ N).coeff n = N.choose n * 2 ^ n := by
  have e : (1 + 2 * X : ℕ[X]) = 1 + Polynomial.C 2 * X := by simp
  rw [e]
  exact coeff_linpow_nat 2 N n

theorem feed_mult_le (G0 g0 h t : ℕ) (hh : h ≤ t) :
    G0.choose h * 4 ^ h * ((g0 - G0).choose (t - h) * 2 ^ (t - h)) ≤
      ((1 + 4 * X : ℕ[X]) ^ G0 * (1 + 2 * X) ^ (g0 - G0)).coeff t := by
  rw [coeff_mul]
  have hm : (h, t - h) ∈ Finset.antidiagonal t := by
    rw [Finset.mem_antidiagonal]; omega
  calc G0.choose h * 4 ^ h * ((g0 - G0).choose (t - h) * 2 ^ (t - h))
      = ((1 + 4 * X : ℕ[X]) ^ G0).coeff h * ((1 + 2 * X : ℕ[X]) ^ (g0 - G0)).coeff (t - h) := by
        rw [coeff_four_pow, coeff_two_pow]
    _ ≤ ∑ x ∈ Finset.antidiagonal t, ((1 + 4 * X : ℕ[X]) ^ G0).coeff x.1 *
          ((1 + 2 * X : ℕ[X]) ^ (g0 - G0)).coeff x.2 :=
        Finset.single_le_sum (f := fun x : ℕ × ℕ => ((1 + 4 * X : ℕ[X]) ^ G0).coeff x.1 *
          ((1 + 2 * X : ℕ[X]) ^ (g0 - G0)).coeff x.2) (fun _ _ => Nat.zero_le _) hm

theorem feed_le (W : Occupancy) (q a b l i g F G n t h : ℕ)
    (ha : 1 ≤ a) (hb : b ≤ 4 * a) (hn : n ≤ l) (ht : t ≤ n) (hh : h ≤ t) (hGg : G ≤ g)
    (hval : l - n + i + (g + t) ≤ q)
    (hfit : ¬ 1 < G + h → foldAge W q a b 1 (l - n) i (g + t) F (G + h) < large) :
    Intake.feed (Flow.sample W q a b) l i g F G n t h ≤
      wsum W q (l - n) i (g + t) F (G + h) * ((q - (l - n + i)).choose n * 4 ^ n) +
      comb (G + h) h * 4 ^ h * (comb (g + t - (G + h)) (t - h) * 2 ^ (t - h)) := by
  unfold Intake.feed
  by_cases hc : 1 < G + h
  · rw [if_pos hc]
    exact Nat.zero_le _
  · rw [if_neg hc]
    have hfit' := hfit hc
    generalize hM : comb (G + h) h * 4 ^ h * (comb (g + t - (G + h)) (t - h) * 2 ^ (t - h)) = M
    have hG0 : G + h ≤ g + t := by omega
    have hs := sample_ceil_le W q a b (l - n) i (g + t) F (G + h) (n - t) ha hfit'
    have hfd := fold_dom W q a b (l - n) i (g + t) F (G + h) n hG0 hb hval
    have hM1 : M ≤ ((1 + 4 * X : ℕ[X]) ^ (G + h) * (1 + 2 * X) ^ (g + t - (G + h))).coeff t := by
      rw [← hM, comb_eq, comb_eq]
      exact feed_mult_le (G + h) (g + t) h t hh
    have hd : 0 < a ^ (q - (l - n + i + (g + t))) := pow_pos (by omega) _
    set P := foldPoly W q a b (l - n) i (g + t) F (G + h) with hP
    set F0 : ℕ[X] := (1 + 4 * X : ℕ[X]) ^ (G + h) * (1 + 2 * X) ^ (g + t - (G + h)) with hF0
    set d := a ^ (q - (l - n + i + (g + t))) with hdd
    have hM2 : M * P.coeff (n - t) ≤ (F0 * P).coeff n := by
      rw [coeff_mul]
      have hm : (t, n - t) ∈ Finset.antidiagonal n := by
        rw [Finset.mem_antidiagonal]; omega
      calc M * P.coeff (n - t) ≤ F0.coeff t * P.coeff (n - t) := Nat.mul_le_mul_right _ hM1
        _ ≤ ∑ x ∈ Finset.antidiagonal n, F0.coeff x.1 * P.coeff x.2 :=
          Finset.single_le_sum (f := fun x : ℕ × ℕ => F0.coeff x.1 * P.coeff x.2)
            (fun _ _ => Nat.zero_le _) hm
    have hlast : (F0 * P).coeff n ≤ d * (wsum W q (l - n) i (g + t) F (G + h) *
        ((q - (l - n + i)).choose n * 4 ^ n)) :=
      Nat.le_trans hfd (Nat.le_of_eq (by ring))
    calc M * Flow.sample W q a b (l - n) i (g + t) F (G + h) (n - t)
        ≤ M * (P.coeff (n - t) / d + 1) := Nat.mul_le_mul_left _ hs
      _ = M * (P.coeff (n - t) / d) + M := by ring
      _ ≤ M * P.coeff (n - t) / d + M :=
        Nat.add_le_add_right (Nat.mul_div_le_mul_div_assoc _ _ _) _
      _ ≤ (F0 * P).coeff n / d + M :=
        Nat.add_le_add_right (Nat.div_le_div_right hM2) _
      _ ≤ wsum W q (l - n) i (g + t) F (G + h) * ((q - (l - n + i)).choose n * 4 ^ n) + M :=
        Nat.add_le_add_right (Nat.div_le_of_le_mul hlast) _

#print axioms coeff_two_pow
#print axioms feed_mult_le
#print axioms feed_le
end WarmCore.Intake.Light
