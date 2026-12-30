import Uniform2752RetainedPrefixDeductions

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {I X : Type} [DecidableEq X] {n q : ℕ}
    (pick : X → I → Fin q) (e : Fin n ≃ X) (D : Finset I)

def number (x : X) := (e.symm x).val

theorem number_injective : Function.Injective (number e) :=
  fun _ _ eq => e.symm.injective (Fin.ext eq)

theorem group_rank (R : Finset X) (x : X) (hx : x ∈ R)
    (inj : ∀ i ∈ D, Set.InjOn (fun y => pick y i) ↑R) :
    Deduction pick e D x (beforeSet (number e) R x) := by
  refine ⟨fun _ h => (mem_filter.mp h).2,?_,?_⟩
  · exact fun i hi => (inj i hi).mono (filter_subset _ _)
  intro i hi y hy eq
  obtain ⟨mem,lt⟩ := mem_filter.mp hy
  exact lt.ne (congrArg (number e) (inj i hi mem hx eq.symm))

theorem deduction_none (x : X) : Deduction pick e D x ∅ := by
  constructor <;> simp

theorem earlier_union (A R : Finset X) (x : X) (apart : Disjoint A R)
    (early : ∀ y ∈ A, e.symm y < e.symm x) :
    (beforeSet (number e) (A ∪ R) x).card =
      A.card + (beforeSet (number e) R x).card := by
  have eq : (A.filter fun y => number e y < number e x) = A :=
    filter_true_of_mem fun y hy => early y hy
  unfold beforeSet
  rw [filter_union,eq,card_union_of_disjoint (apart.mono_right (filter_subset _ _))]

theorem before_image {Y : Type} [Fintype Y] [DecidableEq Y]
    (f : Y → X) (hf : Function.Injective f) (x : Y) :
    (beforeSet (number e) (univ.image f) (f x)).card =
      (beforeSet (number e ∘ f) univ x).card := by
  unfold beforeSet
  rw [filter_image,card_image_of_injective _ hf]
  rfl

#print axioms group_rank
#print axioms earlier_union
#print axioms before_image
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
