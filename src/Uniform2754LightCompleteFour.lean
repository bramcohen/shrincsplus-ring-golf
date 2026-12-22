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

#print axioms paid_four
#print axioms complete_from_five
end CompleteInvoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
