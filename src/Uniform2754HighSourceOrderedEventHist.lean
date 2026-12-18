import Uniform2754HighSourceOrderedEventCore
/-!
R1 and the abstract part of R2 for the core sum `GC` (danieljperry-c1).
No `sorry`.  Additive.  Imports `...OrderedEventCore`.

* `HW n t T h` : the weight of one history `h : Fin n -> Finset Site` of later slices below the
  first slice `T` of date `t` (`h 0` is the slice of date `t + 1`).  It is zero unless every slice
  lies in the kids of the previous slice with its root, every node is justified (`coreOK`) and
  the last slice lies in the roots; otherwise it is the product over the dates of
  `(1 + a)^|slice ∩ roots| (1 + b)^pairsOf (slice ∪ roots)` (no `b` at the last date) times
  `pp ^ |next slice|`.
* `GC_eq_sum` (**R1**) : `GC n t T = sum over histories h of HW n t T h`.
* `compat_sum_le` (**R2, abstract part**) : for any finite set of polymers with nonnegative
  weights and any admissibility predicate on families,
  `sum over admissible families of prod w <= prod (1 + w)`.
* `prod_one_add_le_inv` : `prod (1 + w) <= 1 / (1 - sum w)` (rational stand-in for `exp`).
* `compat_sum_le_budget` : total polymer weight `<= 3/13` gives the bound `13/10`.

What is left for R2 on top of this file: the bijection between the histories of nonzero weight
and the admissible (pairwise non-touching) families of connected components, with `HW` the
product of the component weights.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- The weight of one history `h` of later slices below the first slice `T` (date `t`):
`h 0` is the slice of date `t + 1`, and so on for `n` dates. -/
def HW (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) :
    (n : ℕ) → ℕ → Finset Site → (Fin n → Finset Site) → ℚ
  | 0, t, T, _ => if T ⊆ roots t then (1 + a t) ^ (T ∩ roots t).card else 0
  | n + 1, t, T, h => (1 + a t) ^ (T ∩ roots t).card *
      ((1 + b t) ^ pairsOf (T ∪ roots t) *
      if h 0 ⊆ kids (T ∪ roots t) ∧ coreOK (roots t) T (h 0) then
        (F (t + 1) / (q * r t + F (t + 1))) ^ (h 0).card *
          HW q r F roots a b n (t + 1) (h 0) (Fin.tail h)
      else 0)

/-- **R1.**  `GC` is the sum of the history weights over all histories of slices. -/
theorem GC_eq_sum (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) :
    ∀ (n t : ℕ) (T : Finset Site),
      GC q r F roots a b n t T = ∑ h : Fin n → Finset Site, HW q r F roots a b n t T h := by
  intro n
  induction n with
  | zero =>
    intro t T
    simp [GC, HW]
  | succ n ih =>
    intro t T
    rw [GC]
    simp only [HW]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine congrArg _ (congrArg _ ?_)
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Finset Site)).sum_comp, Fintype.sum_prod_type]
    have hpow : (kids (T ∪ roots t)).powerset =
        (Finset.univ : Finset (Finset Site)).filter (fun T' => T' ⊆ kids (T ∪ roots t)) := by
      ext T'
      simp
    rw [hpow, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T' _ => ?_
    simp only [Fin.consEquiv_apply, Fin.cons_zero]
    by_cases h1 : T' ⊆ kids (T ∪ roots t)
    · by_cases h2 : coreOK (roots t) T T'
      · have ht : ∀ x : Fin n → Finset Site,
            Fin.tail ((Fin.consEquiv fun _ : Fin (n + 1) => Finset Site) (T', x)) = x :=
          fun x => Fin.tail_cons _ _
        simp only [h1, h2, and_self, if_true, ht]
        rw [ih (t + 1) T', Finset.mul_sum]
      · simp [h1, h2]
    · simp [h1]

/-- **R2, abstract part.**  A sum over the admissible families of polymers of the product of
their weights is at most the product of `1 + w` over all polymers. -/
theorem compat_sum_le {ι : Type*} [DecidableEq ι] (P : Finset ι) (w : ι → ℚ) (hw : ∀ i ∈ P, 0 ≤ w i)
    (ok : Finset ι → Prop) :
    ∑ A ∈ P.powerset.filter ok, ∏ i ∈ A, w i ≤ ∏ i ∈ P, (1 + w i) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun A hA _ => Finset.prod_nonneg fun i hi => hw i (Finset.mem_powerset.1 hA hi))

/-- A rational form of `prod (1 + w) <= exp (sum w)`: the product is at most `1 / (1 - sum)`. -/
theorem prod_one_add_le_inv {ι : Type*} [DecidableEq ι] (P : Finset ι) (w : ι → ℚ) :
    (∀ i ∈ P, 0 ≤ w i) → ∑ i ∈ P, w i < 1 →
      ∏ i ∈ P, (1 + w i) ≤ 1 / (1 - ∑ i ∈ P, w i) := by
  induction P using Finset.induction_on with
  | empty => intro _ _; simp
  | insert i s hi ih =>
    intro hw hs
    rw [Finset.sum_insert hi] at hs ⊢
    rw [Finset.prod_insert hi]
    have hwi : 0 ≤ w i := hw i (Finset.mem_insert_self i s)
    have hS : 0 ≤ ∑ j ∈ s, w j :=
      Finset.sum_nonneg fun j hj => hw j (Finset.mem_insert_of_mem hj)
    have h2 : 0 < 1 - ∑ j ∈ s, w j := by linarith
    have h1 : 0 < 1 - (w i + ∑ j ∈ s, w j) := by linarith
    have ih' := ih (fun j hj => hw j (Finset.mem_insert_of_mem hj)) (by linarith)
    calc (1 + w i) * ∏ j ∈ s, (1 + w j)
        ≤ (1 + w i) * (1 / (1 - ∑ j ∈ s, w j)) :=
          mul_le_mul_of_nonneg_left ih' (by linarith)
      _ ≤ 1 / (1 - (w i + ∑ j ∈ s, w j)) := by
          rw [mul_one_div, div_le_div_iff₀ h2 h1]
          nlinarith [mul_nonneg hwi hS, mul_nonneg hwi hwi]

/-- The budget form: polymers of total weight at most `3/13` give at most `13/10`. -/
theorem compat_sum_le_budget {ι : Type*} [DecidableEq ι] (P : Finset ι) (w : ι → ℚ) (hw : ∀ i ∈ P, 0 ≤ w i)
    (ok : Finset ι → Prop) (hs : ∑ i ∈ P, w i ≤ 3 / 13) :
    ∑ A ∈ P.powerset.filter ok, ∏ i ∈ A, w i ≤ 13 / 10 := by
  refine (compat_sum_le P w hw ok).trans ((prod_one_add_le_inv P w hw (by linarith)).trans ?_)
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
