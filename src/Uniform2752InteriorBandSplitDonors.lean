import Uniform2752InteriorBandFiber

/-! Separate the interior donors into large and small while
retaining injectivity in both groups. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
  {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ} {I : Finset ρ}

variable {a d : ι → ℚ} {m K D W : Finset ι} {g : ι → Option ι}

theorem Fixed.split (hg : Fixed m K g) (e : remaining K D g = W) :
    (keep W g,keep (K \ W) g) ∈ injections (m \ D) W ×ˢ injections (m ∩ D) (K \ W) := by
  obtain ⟨left,right⟩ := mem_product.mp (hg.decompose e)
  have opt := Fintype.mem_piFinset.mp right
  refine mem_product.mpr ⟨left,mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩⟩
  · intro y
    by_cases hy : y ∈ K \ W
    · simp [keep,hy,(hg.1 y).mpr (mem_sdiff.mp hy).1]
    simp [keep,hy]
  · intro y x ex
    have a := opt y
    change keep (K \ W) g y ∈ options (m ∩ D) (K \ W) y at a
    change keep (K \ W) g y = some x at ex
    rw [ex] at a
    unfold options at a
    split at a
    · simpa using a
    simp at a
  · intro y z x ey ez
    dsimp only [keep] at ey ez
    split at ey <;> split at ez <;> first | contradiction | exact hg.2.2 _ _ _ ey ez

theorem split_fiber (h : M.Hyp H P) (a1 : ∀ x, 1 ≤ a x) (hw : W ⊆ K) :
    ∑ g ∈ injections m K with remaining K D g = W, (∏ y ∈ K, M.reduced a y (g y)) ≤
      M.residual a (m \ D) W * M.residual a (m ∩ D) (K \ W) := by
  let F := (injections m K).filter fun g => remaining K D g = W
  let splitG := fun g : ι → Option ι => (keep W g,keep (K \ W) g)
  let wt := fun p : (ι → Option ι) × (ι → Option ι) =>
    (∏ y ∈ W, M.reduced a y (p.1 y)) * ∏ y ∈ K \ W, M.reduced a y (p.2 y)
  have ok : ∀ g ∈ F, Fixed m K g := fun _ e => (mem_filter.mp (mem_filter.mp e).1).2
  have inj : Set.InjOn splitG F := fun _ e _ f eq => (ok _ e).unique (ok _ f) eq
  have sub : F.image splitG ⊆ injections (m \ D) W ×ˢ injections (m ∩ D) (K \ W) := by
    intro p hp
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hp
    exact (ok g hg).split (mem_filter.mp hg).2
  have eq (g : ι → Option ι) : (∏ y ∈ K, M.reduced a y (g y)) = wt (splitG g) := by
    rw [← prod_sdiff hw,mul_comm]
    apply congrArg₂ (· * ·)
    · exact prod_congr rfl fun y hy => by simp [splitG,keep,hy]
    exact prod_congr rfl fun y hy => by simp only [splitG,keep,if_pos hy]
  have nn : ∀ p, 0 ≤ wt p := fun p => mul_nonneg
    (prod_nonneg fun y _ => reduced_nonneg h a1 y _) (prod_nonneg fun y _ => reduced_nonneg h a1 y _)
  simp_rw [eq]
  rw [← sum_image inj]
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => nn p)) ?_
  rw [sum_product]
  unfold wt residual
  simp_rw [← mul_sum,← sum_mul]
  exact le_rfl

theorem residual_split (h : M.Hyp H P) (a1 : ∀ x, 1 ≤ a x) (D : Finset ι) :
    M.residual a m K ≤ ∑ W ∈ K.powerset,
      M.residual a (m \ D) W * M.residual a (m ∩ D) (K \ W) := by
  have map : ∀ g ∈ injections m K, remaining K D g ∈ K.powerset :=
    fun g _ => mem_powerset.mpr (filter_subset _ _)
  unfold residual
  rw [← sum_fiberwise_of_maps_to map]
  exact sum_le_sum fun W hW => split_fiber h a1 (mem_powerset.mp hW)

#print axioms residual_split
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
