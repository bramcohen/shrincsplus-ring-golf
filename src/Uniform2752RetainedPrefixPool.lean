import Uniform2752RetainedPrefixInterval

/-! Charge only the labels possible after the revealed prefix.
All distinct earlier labels excluded at a marker or an additional
arrival are deducted before summing the residuals. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {I X : Type} [DecidableEq X] {n q u : ℕ}
    (a : Fin n → Request I (Fin q) X) (D : Finset I) (t : Fin n)
    (i : I) (hi : i ∈ D)

def pool := (seen a D t.val i).2.image (a t).pick

include hi in
theorem in_pool : (a t).pick i ∈ pool a D t i :=
  mem_image_of_mem _ (seen_self a D t.val i hi)

theorem pool_exclude (R : Finset (Fin n)) (early : ∀ r ∈ R, r < t)
    (inj : Set.InjOn (fun r => (a r).pick i) ↑R)
    (avoid : ∀ j ∈ D, ∀ r ∈ R, (a t).pick j ≠ (a r).pick j) :
    (pool a D t i).card + R.card ≤ q := by
  let f := fun r => (a r).pick i
  have sep : Disjoint (pool a D t i) (R.image f) := by
    rw [disjoint_left]
    intro l hl hl'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
    obtain ⟨r,hr,eq⟩ := mem_image.mp hl'
    obtain ⟨mem,same⟩ := (seen_mem a D t.val i j).mp hj
    exact avoid j mem r hr (eq.symm.trans (same r (early r hr)).symm)
  have h := card_le_univ (pool a D t i ∪ R.image f)
  rwa [card_union_of_disjoint sep,card_image_of_injOn inj,Fintype.card_fin] at h

include hi in
theorem pool_fixed
    (forced : ∀ j ∈ D,
      (∀ r : Fin n, r < t → (a r).pick j = (a r).pick i) → (a t).pick j = (a t).pick i) :
    pool a D t i = {(a t).pick i} := by
  refine eq_singleton_iff_unique_mem.mpr ⟨in_pool a D t i hi,?_⟩
  intro l hl
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
  obtain ⟨mem,same⟩ := (seen_mem a D t.val i j).mp hj
  exact forced j mem same

#print axioms pool_exclude
#print axioms pool_fixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
