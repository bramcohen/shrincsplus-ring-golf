import Uniform2752LargeSweepDecode

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

def charge (b : X → ℚ) (e : X → X → ℚ) (R : Finset X) (f : X → Option X) :=
  ∏ y ∈ R, choice b e y (f y)

theorem charge_split {E : X → X → Prop} {A U W R : Finset X} {f : X → Option X}
    (ok : admissible E (A ∪ U) (W ∪ R) f) (out : outward E U W) (dis : Disjoint W R)
    (b : X → ℚ) (e : X → X → ℚ) :
    charge b e (W ∪ R) f =
      charge b e (W ∪ residual R (newest U R f)) (earlier U f) *
        edges e R (newest U R f) := by
  have sub : residual R (newest U R f) ⊆ R := filter_subset _ _
  rw [charge,charge,prod_union dis,prod_union (Disjoint.mono_right sub dis),mul_assoc]
  apply congrArg₂ (· * ·)
  · refine prod_congr rfl fun y hy => ?_
    rw [earlier,if_pos (no_local ok out y (.inr hy))]
  · let p := fun y => choice b e y (earlier U f y)
    change (∏ y ∈ R, choice b e y (f y)) =
      (∏ y ∈ residual R (newest U R f), p y) * _
    rw [mul_comm,edge_product,← prod_attach]
    change (∏ y ∈ R.attach, _) = ∏ y ∈ R.attach, _
    refine prod_congr rfl fun y _ => ?_
    simp only [newest,p,earlier]
    cases eq : f y.val with
    | none => simp [choice,keep,eq]
    | some x =>
      by_cases hx : x ∈ U <;> simp [keep,hx,choice,eq]

#print axioms charge_split
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
