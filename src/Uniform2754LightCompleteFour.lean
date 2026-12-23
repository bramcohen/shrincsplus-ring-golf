import Uniform2754CompleteInvoice

/-! UNTESTED. No size group is possible at load four. The remaining
complete certificates only have to cover loads five through 28. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
noncomputable section
namespace CompleteInvoice

theorem paid_four : Paid 0 (fun _ _ _ => 0) := by
  constructor
  · intro j _ k m possible
    have h := possible.2.2
    change (if m.val = 7 then 10 ≤ (4 : ℕ) else
      m.val+4 < 4 ∧ 8 ≤ k.val+j.val+(m.val+4)) at h
    split at h <;> omega
  · simp

theorem complete_from_five
    (later : ∀ i : Fin 25, 0 < i.val → ∃ ticks, Paid i ticks) :
    totalCost otherRows ≤ (Prices.targets exactRows).complete := by
  apply complete
  intro i
  by_cases h : i.val = 0
  · have eq : i = 0 := Fin.ext h
    subst i
    exact ⟨_, paid_four⟩
  exact later i (by omega)

/-- Load five has a single possible size group. The early dates
below the major threshold need no check. -/
theorem paid_five (u : Fin 44 → Fin 3 → ℕ)
    (pay : ∀ j : Fin 44, inRange j → ∀ k : Fin 3, 5 ≤ k.val+j.val →
      10^6 * Load.commonPrice k (interiorLoad 1) * occurrenceCost (shape j.val 4) k 5 ≤
        (u j k : ℚ) / 2^20)
    (room : (∑ j, ∑ k, u j k) ≤ 1831) :
    Paid 1 (fun j k m => if m = 0 then u j k else 0) := by
  constructor
  · intro j hj k m possible
    have floor : Major.threshold k.val j.val ≤ 5 := possible.1
    have date : 5 ≤ k.val+j.val := by
      by_contra hlt
      have h4 : k.val+j.val ≤ 4 := by omega
      unfold Major.threshold at floor
      generalize k.val+j.val = u at h4 floor
      interval_cases u <;> simp at floor
    have shapeOnly := possible.2.2
    change (if m.val = 7 then 10 ≤ (5 : ℕ) else
      m.val+4 < 5 ∧ 8 ≤ k.val+j.val+(m.val+4)) at shapeOnly
    have eq : m = 0 := by
      apply Fin.ext
      change m.val = 0
      split at shapeOnly <;> omega
    subst m
    rw [if_pos rfl]
    have inside : interior j.val := ⟨hj.1, hj.2.trans (by decide)⟩
    refine le_trans ?_ (pay j hj k date)
    unfold charge
    exact mul_le_mul_of_nonneg_left
      (Sizes.bounded (m := 0) (k := k) (n := 5) inside (by decide))
      (by unfold Load.commonPrice Load.common; positivity)
  · change (∑ j, ∑ k, ∑ m : Fin 8, if m = 0 then u j k else 0) ≤ 1831
    simpa using room

#print axioms paid_five
#print axioms paid_four
#print axioms complete_from_five
end CompleteInvoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
