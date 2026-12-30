import Uniform2752LargeFirstReadAssigned

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X Y : Type} [DecidableEq X] [Fintype X]

def injections (S U : Finset X) :=
  (univ : Finset (↥S → X)).filter fun f => Function.Injective f ∧ ∀ y, f y ∈ U

def assignCost (e : X → X → ℚ) (S U : Finset X) :=
  ∑ f ∈ injections S U, ∏ y, e (f y) y.val

theorem assign_le (e : X → X → ℚ) (nn : ∀ x y, 0 ≤ e x y) (R T U : Finset X) :
    (∑ f ∈ assigned R T with tails f ⊆ U, edges e R f) ≤ assignCost e (R \ T) U := by
  let A := (assigned R T).filter fun f => tails f ⊆ U
  let g := source (R := R) (T := T)
  have inj : Set.InjOn g ↑A := fun _ hf _ hg =>
    source_inj (mem_filter.mp hf).1 (mem_filter.mp hg).1
  have sub : A.image g ⊆ injections (R \ T) U := by
    intro a ha
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
    obtain ⟨h,le⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨mem_univ _,source_unique h,?_⟩
    intro y
    exact le (mem_filter.mpr ⟨mem_univ _,_,at_source h y⟩)
  unfold assignCost
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (fun a _ _ => prod_nonneg fun y _ => nn _ _))
  rw [sum_image inj]
  exact le_of_eq (sum_congr rfl fun f hf => edges_source (mem_filter.mp hf).1 e)

/-- Injectivity is retained as the first-root menu is expanded. -/
theorem assignments_le (D : Finset Y) (site : Y → Finset X) (fee : Y → ℚ)
    (p : X → ℚ) (e : X → X → ℚ)
    (hn : ∀ y ∈ D, 0 ≤ fee y) (hp : ∀ x, 0 ≤ p x) (he : ∀ x y, 0 ≤ e x y)
    (R T : Finset X) :
    (∑ f ∈ assigned R T, acquire (menuCoefficient D site fee) p (tails f) * edges e R f) ≤
      ∑ y ∈ D, fee y * plain p (site y) * assignCost e (R \ T) (site y) := by
  simp_rw [acquire_menu,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun y hy => ?_
  simp only [ite_mul,zero_mul,← sum_filter,← mul_sum]
  exact mul_le_mul_of_nonneg_left (assign_le e he R T (site y))
    (mul_nonneg (hn y hy) (prod_nonneg fun x _ => hp x))

#print axioms assignments_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
