import Uniform2754HighSourceOrderedEventMass
/-!
The pair-merge correction as pairs of paths (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`Dsum` is the majorant of `Dbar` with the diagonal source ADDED (so it is nonnegative):
`Dsum 0 = 0`, `Dsum (s+1) c c' = [c = c'] Ubar (s+1) c + pp s ^ 2 * sum_(x,x') Tm c x * Tm c' x' * Dsum s x x'`.
* `Dbar_le_Dsum` : `Dbar s c c' <= Dsum s c c'`.
* `Dsum_eq` : `Dsum s c c' = sum over j <= s of PiP j s ^ 2 * sum_y Ubar j y * (Wc (s-j) y c * Wc (s-j) y c')`
  (a diagonal source at date `j` at the site `y` spreads as a PAIR of descent paths from `y`, both open).
* `Dsum_le` : `Dsum s c c' <= sum over j <= s of PiP j s ^ 2 * (Wb (s-j) ^ 2 * sum_y Ubar j y)`, `Wb m = (2^m+2048)/2049`.
Rule used: no `congr` on sums over `Site`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def Dsum (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) : ℕ → Site → Site → ℚ
  | 0, _, _ => 0
  | s + 1, c, c' => (if c = c' then Ubar q r F roots (s + 1) c else 0) +
      pp q r F s ^ 2 * ∑ x, ∑ x', Tm c x * Tm c' x' * Dsum q r F roots s x x'

theorem Wc_nonneg (m : ℕ) (x c : Site) : 0 ≤ Wc m x c := by
  unfold Wc
  exact Finset.sum_nonneg fun u _ => by split_ifs <;> norm_num

theorem Dsum_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site) :
    ∀ s c c', 0 ≤ Dsum q r F roots s c c' := by
  intro s
  induction s with
  | zero => intro c c'; simp [Dsum]
  | succ s ih =>
    intro c c'
    simp only [Dsum.eq_2]
    refine add_nonneg ?_ (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ =>
        mul_nonneg (mul_nonneg (Tm_nonneg c x) (Tm_nonneg c' x')) (ih x x')))
    split_ifs
    · exact Ubar_nonneg hr roots _ c
    · exact le_rfl

theorem Dbar_le_Dsum {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site) :
    ∀ s c c', Dbar q r F roots s c c' ≤ Dsum q r F roots s c c' := by
  intro s
  induction s with
  | zero => intro c c'; simp [Dbar, Dsum]
  | succ s ih =>
    intro c c'
    have hnn : 0 ≤ pp q r F s ^ 2 * ∑ x, ∑ x', Tm c x * Tm c' x' * Dsum q r F roots s x x' :=
      mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ =>
          mul_nonneg (mul_nonneg (Tm_nonneg c x) (Tm_nonneg c' x')) (Dsum_nonneg hr roots s x x'))
    by_cases hcc : c = c'
    · subst hcc
      simp only [Dbar.eq_2, Dsum.eq_2, if_true]
      nlinarith [sq_nonneg (Ubar q r F roots (s + 1) c)]
    · simp only [Dbar.eq_2, Dsum.eq_2, if_neg hcc, zero_add]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ =>
        mul_le_mul_of_nonneg_left (ih x x') (mul_nonneg (Tm_nonneg c x) (Tm_nonneg c' x'))

theorem sum3 {ι : Type} (S : Finset ι) (f : ι → Site → Site → ℚ) :
    ∑ j ∈ S, ∑ x, ∑ x', f j x x' = ∑ x, ∑ x', ∑ j ∈ S, f j x x' := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

theorem pair_step (m : ℕ) (y c c' : Site) :
    Wc (m + 1) y c * Wc (m + 1) y c' =
      ∑ x, ∑ x', Tm c x * Tm c' x' * (Wc m y x * Wc m y x') := by
  rw [Wc_succ, Wc_succ, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring

theorem Dsum_eq {q : ℚ} {r F : ℕ → ℚ} (roots : ℕ → Finset Site) :
    ∀ s c c', Dsum q r F roots s c c' =
      ∑ j ∈ Finset.range (s + 1), PiP q r F j s ^ 2 *
        ∑ y, Ubar q r F roots j y * (Wc (s - j) y c * Wc (s - j) y c') := by
  intro s
  induction s with
  | zero =>
    intro c c'
    simp [Dsum, Ubar]
  | succ s ih =>
    intro c c'
    simp only [Dsum.eq_2]
    rw [Finset.sum_range_succ]
    have hlast : PiP q r F (s + 1) (s + 1) ^ 2 *
        ∑ y, Ubar q r F roots (s + 1) y * (Wc (s + 1 - (s + 1)) y c * Wc (s + 1 - (s + 1)) y c') =
        if c = c' then Ubar q r F roots (s + 1) c else 0 := by
      have e1 : PiP q r F (s + 1) (s + 1) = 1 := by simp [PiP]
      rw [e1, Nat.sub_self]
      simp only [Wc_zero]
      by_cases h : c = c'
      · subst h
        simp
      · rw [if_neg h, one_pow, one_mul]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hy : y = c
        · subst hy
          simp [h]
        · simp [hy]
    rw [hlast, add_comm]
    refine congrArg₂ (· + ·) ?_ rfl
    -- the propagated part
    have hS : ∀ x x', Dsum q r F roots s x x' =
        ∑ j ∈ Finset.range (s + 1), PiP q r F j s ^ 2 *
          ∑ y, Ubar q r F roots j y * (Wc (s - j) y x * Wc (s - j) y x') := fun x x' => ih x x'
    have hA : ∑ x, ∑ x', Tm c x * Tm c' x' * Dsum q r F roots s x x' =
        ∑ j ∈ Finset.range (s + 1), PiP q r F j s ^ 2 * ∑ x, ∑ x', Tm c x * Tm c' x' *
          ∑ y, Ubar q r F roots j y * (Wc (s - j) y x * Wc (s - j) y x') := by
      have h1 : ∀ x x' : Site, Tm c x * Tm c' x' * Dsum q r F roots s x x' =
          ∑ j ∈ Finset.range (s + 1), Tm c x * Tm c' x' * (PiP q r F j s ^ 2 *
            ∑ y, Ubar q r F roots j y * (Wc (s - j) y x * Wc (s - j) y x')) := by
        intro x x'
        rw [hS, Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => h1 x x')),
        ← sum3]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x' _ => by ring
    rw [hA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hle : j ≤ s := by
      have := Finset.mem_range.mp hj
      omega
    have hm : s + 1 - j = (s - j) + 1 := by omega
    rw [PiP_succ q r F hle, hm]
    simp only [pair_step]
    have e : ∑ y, Ubar q r F roots j y * ∑ x, ∑ x', Tm c x * Tm c' x' *
        (Wc (s - j) y x * Wc (s - j) y x') =
        ∑ x, ∑ x', Tm c x * Tm c' x' *
          ∑ y, Ubar q r F roots j y * (Wc (s - j) y x * Wc (s - j) y x') := by
      have h2 : ∀ y : Site, Ubar q r F roots j y * ∑ x, ∑ x', Tm c x * Tm c' x' *
          (Wc (s - j) y x * Wc (s - j) y x') =
          ∑ x, ∑ x', Ubar q r F roots j y * (Tm c x * Tm c' x' *
            (Wc (s - j) y x * Wc (s - j) y x')) := by
        intro y
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun y _ => h2 y), sum3]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e]
    ring

theorem Dsum_le {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    (s : ℕ) (c c' : Site) :
    Dsum q r F roots s c c' ≤ ∑ j ∈ Finset.range (s + 1), PiP q r F j s ^ 2 *
      ((((2 ^ (s - j) + 2048) / 2049 : ℕ) : ℚ) ^ 2 * ∑ y, Ubar q r F roots j y) := by
  rw [Dsum_eq]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  set W : ℚ := (((2 ^ (s - j) + 2048) / 2049 : ℕ) : ℚ) with hW
  have hW0 : 0 ≤ W := Nat.cast_nonneg _
  rw [sq, mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul (Wc_le (s - j) y c) (Wc_le (s - j) y c') (Wc_nonneg (s - j) y c') hW0)
    (Ubar_nonneg hr roots j y)
  calc Ubar q r F roots j y * (Wc (s - j) y c * Wc (s - j) y c')
      ≤ Ubar q r F roots j y * (W * W) := h
    _ = W * (W * Ubar q r F roots j y) := by ring

#print axioms Dbar_le_Dsum
#print axioms Dsum_eq
#print axioms Dsum_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
