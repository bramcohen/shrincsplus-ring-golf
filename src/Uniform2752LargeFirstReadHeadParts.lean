import Uniform2752LargeFirstReadAssignmentSum

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X] {S W : Finset X}

def partOf (A : Finset X) (f : ↥S → X) :=
  S.filter fun y => ∀ h : y ∈ S, f ⟨y,h⟩ ∈ A

def restrictHeads (sub : W ⊆ S) (f : ↥S → X) : ↥W → X :=
  fun y => f ⟨y.val,sub y.property⟩

def headParts (sub : W ⊆ S) (f : ↥S → X) :=
  (restrictHeads sub f,restrictHeads (show S \ W ⊆ S from sdiff_subset) f)

omit [Fintype X] in
theorem parts_inj (sub : W ⊆ S) : Function.Injective (headParts sub) := by
  intro f g eq
  obtain ⟨left,right⟩ := Prod.mk.inj eq
  funext y
  by_cases h : y.val ∈ W
  · exact congrFun left ⟨y.val,h⟩
  exact congrFun right ⟨y.val,mem_sdiff.mpr ⟨y.property,h⟩⟩

omit [Fintype X] [DecidableEq X] in
theorem restricted_inj (sub : W ⊆ S) {f : ↥S → X} (inj : Function.Injective f) :
    Function.Injective (restrictHeads sub f) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : ↥S => z.val) (inj h))

theorem parts_mem {U A B : Finset X} (sub : W ⊆ S) (cover : U ⊆ A ∪ B)
    {f : ↥S → X} (hf : f ∈ injections S U) (eq : partOf A f = W) :
    headParts sub f ∈ injections W A ×ˢ injections (S \ W) B := by
  obtain ⟨inj,mem⟩ := (mem_filter.mp hf).2
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,restricted_inj sub inj,?_⟩,
    mem_filter.mpr ⟨mem_univ _,restricted_inj sdiff_subset inj,?_⟩⟩
  · intro y
    exact (mem_filter.mp (show y.val ∈ partOf A f from by rw [eq]; exact y.property)).2 _
  intro y
  obtain ⟨ys,out⟩ := mem_sdiff.mp y.property
  refine (mem_union.mp (cover (mem ⟨y.val,ys⟩))).resolve_left ?_
  intro ha
  apply out
  apply (congrArg (fun T : Finset X => y.val ∈ T) eq).mp
  exact mem_filter.mpr ⟨ys,fun _ => ha⟩

omit [Fintype X] in
theorem parts_prod (sub : W ⊆ S) (f : ↥S → X) (e : X → X → ℚ) :
    ∏ y, e (f y) y.val =
      (∏ y, e ((headParts sub f).1 y) y.val) * (∏ y, e ((headParts sub f).2 y) y.val) := by
  let g := fun y => if h : y ∈ S then e (f ⟨y,h⟩) y else 0
  have eq (T : Finset X) (ht : T ⊆ S) :
      ∏ y ∈ T, g y = ∏ y, e (restrictHeads ht f y) y.val := by
    rw [← prod_attach]
    exact prod_congr rfl fun y _ => dif_pos (ht y.property)
  have full : ∏ y ∈ S, g y = ∏ y, e (f y) y.val := eq S (Subset.rfl)
  rw [← full,← prod_sdiff sub,mul_comm,eq W sub,eq _ sdiff_subset]
  rfl

#print axioms parts_prod
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
