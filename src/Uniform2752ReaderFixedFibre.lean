import Uniform2752ReaderRestrict

/-! ReaderPhysicalPlaces2752 §1. On the finite schedule the same
permutation restricts to each fibre of unclassified assignments. -/
namespace Uniform2752.Reader.Schedule.Sched
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {D α : Type} [DecidableEq D] (s : Sched D α) (m : ℕ) (z : D → α)

abbrev Fibre := {x : D → α // ∀ d, s.cls d = none → x d = z d}

theorem unchanged (x : D → α) (d : D) (h : s.cls d = none) :
    s.placeUpTo m x d = x d :=
  s.placed_off m x d (fun _ _ => by rw [h]; simp)

def fibrePerm : s.Fibre z ≃ s.Fibre z where
  toFun x := ⟨s.placeUpTo m x.val, fun d h => (s.unchanged m x.val d h).trans (x.property d h)⟩
  invFun x := ⟨(s.placeUpTo m).symm x.val, fun d h => by
    have e := s.unchanged m ((s.placeUpTo m).symm x.val) d h
    rw [Equiv.apply_symm_apply] at e
    exact e.symm.trans (x.property d h)⟩
  left_inv x := Subtype.ext ((s.placeUpTo m).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((s.placeUpTo m).apply_symm_apply x.val)

theorem fibre_sum [Fintype D] [Fintype α] [DecidableEq α] {β : Type} [AddCommMonoid β]
    (f : s.Fibre z → β) : ∑ x, f (s.fibrePerm m z x) = ∑ x, f x :=
  Equiv.sum_comp (s.fibrePerm m z) f

end
end Uniform2752.Reader.Schedule.Sched
