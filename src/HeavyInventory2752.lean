import Uniform2754ChainOrderedProofFold

/-! FinalDate2752 §Prices. Bound the three nonselection coefficients,
including away times fresh as a product. Only reinsert selected lanes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Reentry.Uniform2754.HighSource
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

structure Lane where
  stay : ℚ
  join : ℚ
  extra : ℚ

variable {I : Type} [DecidableEq I] (W : I → Rates) (U : I → Lane)
    (f : ℕ → ℕ → ℚ)

structure Controls : Prop where
  away : ∀ i, 0 ≤ (W i).away
  joins : ∀ i, 0 ≤ (W i).joins
  fresh : ∀ i, 0 ≤ (W i).away * (W i).fresh
  a : ∀ i, (W i).away ≤ (U i).stay
  j : ∀ i, (W i).joins ≤ (U i).join
  z : ∀ i, (W i).away * (W i).fresh ≤ (U i).extra
  selected : ∀ i, 0 ≤ (W i).selected
  restore : ∀ i, (W i).selected ≠ 0 → 1 ≤ (U i).stay

/-- The terminal evaluation on an ordered list of factors of U. -/
def applyLanes : List I → ℕ → ℕ → ℚ
  | [] => f
  | i :: xs => fun c r =>
      (U i).stay * applyLanes xs c r + (U i).extra * applyLanes xs c (r+1) +
        (U i).join * applyLanes xs (c+1) r

theorem reinsert (ctl : Controls W U) (nn : ∀ c r, 0 ≤ f c r)
    (S : Finset I) (nz : ∀ i ∈ S, (W i).selected ≠ 0)
    (xs : List I) (hd : xs.Nodup) (c r : ℕ) :
    0 ≤ tally (xs.toFinset \ S) W f c r ∧
    tally (xs.toFinset \ S) W f c r ≤ applyLanes U f xs c r := by
  induction xs generalizing c r with
  | nil => simpa [tally,choices,applyLanes] using nn c r
  | cons i xs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp hd
    have b := ih tail c r
    have z := ih tail c (r+1)
    have j := ih tail (c+1) r
    have az := mul_nonneg ((ctl.fresh i).trans (ctl.z i)) (z.1.trans z.2)
    have aj := mul_nonneg ((ctl.joins i).trans (ctl.j i)) (j.1.trans j.2)
    rw [List.toFinset_cons, applyLanes]
    by_cases mem : i ∈ S
    · rw [show insert i xs.toFinset \ S = xs.toFinset \ S by
        ext u; by_cases e : u = i <;> simp [e,mem]]
      have a := mul_le_mul_of_nonneg_right (ctl.restore i (nz i mem)) (b.1.trans b.2)
      rw [one_mul] at a
      exact ⟨b.1, ((b.2.trans a).trans (le_add_of_nonneg_right az)).trans
        (le_add_of_nonneg_right aj)⟩
    · rw [show insert i xs.toFinset \ S = insert i (xs.toFinset \ S) by
        ext u; by_cases e : u = i <;> simp [e,mem]]
      rw [tallyInsert _ _ _ _ _ (by simp [out]),mul_add,← mul_assoc]
      constructor
      · exact add_nonneg (add_nonneg (mul_nonneg (ctl.away i) b.1)
          (mul_nonneg (ctl.fresh i) z.1)) (mul_nonneg (ctl.joins i) j.1)
      · exact add_le_add (add_le_add
          (mul_le_mul (ctl.a i) b.2 b.1 ((ctl.away i).trans (ctl.a i)))
          (mul_le_mul (ctl.z i) z.2 z.1 ((ctl.fresh i).trans (ctl.z i))))
          (mul_le_mul (ctl.j i) j.2 j.1 ((ctl.joins i).trans (ctl.j i)))

theorem separate_inventory (ctl : Controls W U) (nn : ∀ c r, 0 ≤ f c r)
    (A : Finset I) (xs : List I) (hd : xs.Nodup) (d c r : ℕ) :
    evaluate (inventory xs.toFinset A W) f d c r ≤
      subsetCost (xs.toFinset ∩ A) (fun i => (W i).selected) d * applyLanes U f xs c r := by
  rw [← compiled, family, subsetCost, sum_mul]
  refine sum_le_sum fun S _ => ?_
  by_cases h : ∀ i ∈ S, (W i).selected ≠ 0
  · exact mul_le_mul_of_nonneg_left (reinsert W U f ctl nn S h xs hd c r).2
      (prod_nonneg fun i _ => ctl.selected i)
  · push Not at h
    obtain ⟨i,hi,e⟩ := h
    rw [prod_eq_zero hi e,zero_mul,zero_mul]

#print axioms reinsert
#print axioms separate_inventory
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
