import HeavyRankObserved2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Meeting
open Read Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

namespace Projection
open Paths Reentry GuardPower.Exchange
attribute [local irreducible] Finset.univ
variable {q : ℕ} (k : Fin 3) (a : Fin q → Ticket) (r : Ticket)
  (f : Fin 11 → Option (Fin 4))
variable (o : ∀ z, Slots k a r z (f z) ≃ ↥(labels k a r z))
open PhysicalRanks Reentry.LargePort.MiddleBook
variable {n c : ℕ} (d : Fin n → ↥shifts) (e : ListKey (Fin q) c n)
  (w : Trials (Fin q) → ℚ) (A : All (Fin q) → Core k)

theorem envelope_bound (P : Slice (Keys k a r f) → ℚ) (nn : ∀ x, 0 ≤ P x)
    (bound : ∀ Y D U, ∀ v ∈ GuardPower.Exchange.fibre k d e A Y D U,
      0 < w v → w v ≤ P (observedRanks k a r f o v)) :
    (avg fun Y => avg fun D => avg (envelope k w d e A Y D)) ≤
      (∑ x, P x) / ∏ z : Fin 11, (radix z.val : ℚ) ^
        (1 + (number k a r z.val + arrived k a r z)) := by
  letI : Nonempty (Event.Other k) := ⟨⟨0,by positivity⟩⟩
  refine named_bound k a r f o _ P fun Y => ?_
  let X := selectRanks (named k a r f o) Y
  refine le_trans (b:=avg fun _ : All (Fin q) → Event.Other k => P X) ?_ (avgConst _).le
  refine avgMono fun D => ?_
  refine le_trans (b:=avg fun _ : All (Fin q) → Bool => P X) ?_ (avgConst _).le
  refine avgMono fun U => ?_
  by_cases pos : 0 < envelope k w d e A Y D U
  · obtain ⟨v,hv,eq⟩ := realizes k w d e A Y D U pos
    have h := bound Y D U v hv (eq.symm ▸ pos)
    rw [projected_fibre k a r f o d e hv,eq] at h
    exact h
  exact (le_of_not_gt pos).trans (nn X)

end Projection

#print axioms Projection.envelope_bound
end Meeting
end
end Uniform2752.Heavy.Middle
