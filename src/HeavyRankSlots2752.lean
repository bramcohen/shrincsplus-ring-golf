import HeavyRankMean2752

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

abbrev Keys (z : Fin 11) := Unit ⊕ Slots k a r z (f z)

variable (o : ∀ z, Slots k a r z (f z) ≃ ↥(labels k a r z))

def named (z : Fin 11) : Keys k a r f z ↪ Unit ⊕ Fin q where
  toFun := Sum.map id (fun i => (o z i).val)
  inj' := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    exact congrArg Sum.inr ((o z).injective (Subtype.ext (Sum.inr.inj h)))

theorem key_card (z : Fin 11) (order : Slots k a r z (f z) ≃ ↥(labels k a r z)) :
    Fintype.card (Keys k a r f z) = 1 + (Reentry.LargePort.MiddleBook.number k a r z.val +
      Reentry.LargePort.MiddleBook.arrived k a r z) := by
  rw [Keys,Fintype.card_sum,Fintype.card_congr order,Fintype.card_coe,label_count,
    Fintype.card_unit]

open Reentry.LargePort.MiddleBook

theorem named_bound (G : Strip (Unit ⊕ Fin q) → ℚ) (P : Slice (Keys k a r f) → ℚ)
    (h : ∀ y, G y ≤ P (selectRanks (named k a r f o) y)) :
    avg G ≤ (∑ x, P x) / ∏ z : Fin 11, (radix z.val : ℚ) ^
      (1 + (number k a r z.val + arrived k a r z)) := by
  simpa only [fun z => key_card k a r f z (o z)] using project_le (named k a r f o) G P h

end Projection

#print axioms Projection.key_card
#print axioms Projection.named_bound
end Meeting
end
end Uniform2752.Heavy.Middle
