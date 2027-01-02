import Uniform2752LargeFirstReadAssignmentSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
noncomputable section
open Finset
open scoped Classical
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
end
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

theorem assign_nonneg (e : X → X → ℚ) (nn : ∀ x y, 0 ≤ e x y) (S U : Finset X) :
    0 ≤ assignCost e S U :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => nn _ _

theorem assign_split (e : X → X → ℚ) (nn : ∀ x y, 0 ≤ e x y)
    (S U A B : Finset X) (cover : U ⊆ A ∪ B) :
    assignCost e S U ≤ ∑ W ∈ S.powerset,
      assignCost e W A * assignCost e (S \ W) B := by
  have map : ∀ f ∈ injections S U, partOf A f ∈ S.powerset :=
    fun _ _ => mem_powerset.mpr (filter_subset _ _)
  unfold assignCost
  rw [← sum_fiberwise_of_maps_to map]
  refine sum_le_sum fun W hw => ?_
  have sub := mem_powerset.mp hw
  let J := (injections S U).filter fun f => partOf A f = W
  have image : J.image (headParts sub) ⊆ injections W A ×ˢ injections (S \ W) B := by
    intro a ha
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
    exact parts_mem sub cover (mem_filter.mp hf).1 (mem_filter.mp hf).2
  rw [sum_mul]
  simp only [mul_sum]
  rw [← sum_product']
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg image fun a _ _ =>
    mul_nonneg (prod_nonneg fun _ _ => nn _ _) (prod_nonneg fun _ _ => nn _ _))
  rw [sum_image (parts_inj sub).injOn]
  exact le_of_eq (sum_congr rfl fun f _ => parts_prod sub f e)
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
