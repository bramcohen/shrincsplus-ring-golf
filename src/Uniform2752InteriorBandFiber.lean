import Uniform2752InteriorBandPair

/-! Bound a fixed set of remaining destinations. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
  {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ} {I : Finset ρ}

variable {a d : ι → ℚ} {m K D W : Finset ι} {g : ι → Option ι}

def residual (M : Model ι ρ) (a : ι → ℚ) (m W : Finset ι) :=
  ∑ g ∈ injections m W, ∏ y ∈ W, M.reduced a y (g y)

theorem fiber_bound (h : M.Hyp H P) (a1 : ∀ x, 1 ≤ a x)
    (hw : W ⊆ K) (cap : ∀ y ∈ K, ∑ x ∈ m ∩ D, M.reduced a y (some x) ≤ d y) :
    ∑ g ∈ injections m K with remaining K D g = W, (∏ y ∈ K, M.edge (g y) y) ≤
      (∏ x ∈ m, a x) * (M.residual a (m \ D) W * ∏ y ∈ K \ W, d y) := by
  let F := (injections m K).filter fun g => remaining K D g = W
  let splitG := fun g : ι → Option ι => (keep W g,keep (K \ W) g)
  let wt := fun p : (ι → Option ι) × (ι → Option ι) =>
    (∏ y ∈ W, M.reduced a y (p.1 y)) * ∏ y ∈ K \ W, M.reduced a y (p.2 y)
  have ok : ∀ g ∈ F, Fixed m K g := fun _ e => (mem_filter.mp (mem_filter.mp e).1).2
  have inj : Set.InjOn splitG F := fun _ e _ f eq => (ok _ e).unique (ok _ f) eq
  have sub : F.image splitG ⊆ injections (m \ D) W ×ˢ choices (m ∩ D) (K \ W) := by
    intro p hp
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hp
    exact (ok g hg).decompose (mem_filter.mp hg).2
  have eq (g : ι → Option ι) : (∏ y ∈ K, M.reduced a y (g y)) = wt (splitG g) := by
    rw [← prod_sdiff hw,mul_comm]
    apply congrArg₂ (· * ·)
    · exact prod_congr rfl fun y hy => by simp [splitG,keep,hy]
    exact prod_congr rfl fun y hy => by simp only [splitG,keep,if_pos hy]
  have nn : ∀ p, 0 ≤ wt p := fun p => mul_nonneg
    (prod_nonneg fun y _ => reduced_nonneg h a1 y _) (prod_nonneg fun y _ => reduced_nonneg h a1 y _)
  refine le_trans (sum_le_sum fun g hg => (ok g hg).pay h a1) ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun x _ => zero_le_one.trans (a1 x))
  simp_rw [eq]
  rw [← sum_image inj]
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => nn p)) ?_
  rw [sum_product]
  unfold wt residual
  simp_rw [← mul_sum,← sum_mul]
  exact mul_le_mul_of_nonneg_left
    (choices_bound h a1 (fun y hy => cap y (mem_sdiff.mp hy).1))
    (sum_nonneg fun _ _ => prod_nonneg fun y _ => reduced_nonneg h a1 y _)

#print axioms fiber_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
