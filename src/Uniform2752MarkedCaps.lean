import Uniform2752MarkedPartition

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

variable {q : ℕ}

theorem capped_early (k : Fin 3) (extra : Bool) {w t : ℚ} (hw : 0 ≤ w)
    (price : ℕ → ℚ)
    (localCap : ∀ e ∈ endpoints false extra, w *
      (∑ j ∈ range 26, prob q (fun a r => deepAt j k q a r ∧ atPeak k false extra e a r))
        ≤ price e)
    (budget : (∑ e ∈ endpoints false extra, price e) + w * spillS (Event.width k) q ≤ t) :
    w * (∑ j ∈ range 26, prob q (deepAt j k q)) ≤ t := by
  apply early_unrestricted k q hw
  rw [date_partition k extra,mul_add,mul_sum]
  exact (add_le_add (sum_le_sum localCap) le_rfl).trans budget

theorem capped_sweep (k : Fin 3) (E : Bucket q → Ticket → Prop)
    {w t : ℚ} (hw : 0 ≤ w) (price : ℕ → ℚ)
    (localCap : ∀ e ∈ endpoints true false, w *
      prob q (fun a r => E a r ∧ atPeak k true false e a r) ≤ price e)
    (budget : w * sweepCharge k q + (∑ e ∈ endpoints true false, price e) ≤ t) :
    w * prob q E ≤ t := by
  apply sweep_unrestricted k q E hw
  have e : prob q (fun a r => E a r ∧ sweepAllowed (physical k q) a r) =
      ∑ i ∈ endpoints true false, prob q (fun a r => E a r ∧ atPeak k true false i a r) :=
    partition k true false E
  rw [e,mul_add,mul_sum]
  exact (add_le_add le_rfl (sum_le_sum localCap)).trans budget

#print axioms capped_sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
