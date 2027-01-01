import Uniform2752RetainedPrefixChain
import Uniform2752LargeSweepNumbered

/-! Remove the arbitrary ordering after processing the observations.
The direct sum takes its edge arguments in source, destination order. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {I X : Type} [Fintype X] [DecidableEq X] {n q u : ℕ}
    (o : Fin u) (B : Finset (Fin q))
    (p : X → Interval) (pick : X → I → Fin q)
    (base : X → ℚ) (edge : X → X → ℚ)
    (pos : ∀ x, 0 ≤ base x) (nn : ∀ x y, 0 ≤ edge x y)
    (order : Fin n ≃ X)

theorem direct_bound (A : Finset X) (E : X → X → Prop)
    (legal : ∀ x y, edge x y ≠ 0 → x ∈ A ∧ E x y) :
    matchTotal (fun t => (requests o B p pick base (fun y x => edge x y) pos
      (fun y x => nn x y) order t).record.contact) univ ≤
    Donor.direct E base edge A univ := by
  let index : Fin n ≃ ↥(univ : Finset X) := order.trans
    ⟨fun x => ⟨x,mem_univ x⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  refine matchTotal_direct _ index A univ E base edge pos nn ?_ ?_ ?_
  · intro i
    exact le_rfl
  · intro i x _
    exact le_rfl
  intro i x _ h
  exact legal x (order i) h

#print axioms direct_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
