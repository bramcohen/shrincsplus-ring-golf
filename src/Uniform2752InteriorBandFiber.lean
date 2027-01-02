import Uniform2752InteriorBandReduced

namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1200000

section
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
  {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ} {I : Finset ρ}

variable {a d : ι → ℚ} {m K : Finset ι}

def options (m K : Finset ι) (y : ι) : Finset (Option ι) :=
  if y ∈ K then m.image some else {none}

def choices (m K : Finset ι) := Fintype.piFinset (options m K)

theorem choices_bound (h : M.Hyp H P) (a1 : ∀ x, 1 ≤ a x)
    (cap : ∀ y ∈ K, ∑ x ∈ m, M.reduced a y (some x) ≤ d y) :
    ∑ g ∈ choices m K, (∏ y ∈ K, M.reduced a y (g y)) ≤ ∏ y ∈ K, d y := by
  let f (y : ι) (o : Option ι) := if y ∈ K then M.reduced a y o else 1
  have eq (g : ι → Option ι) : (∏ y ∈ K, M.reduced a y (g y)) = ∏ y, f y (g y) := by
    simp only [f,prod_ite_mem,univ_inter]
  simp_rw [eq]
  unfold choices
  rw [← prod_univ_sum]
  have atY (y : ι) : ∑ o ∈ options m K y, f y o =
      if y ∈ K then ∑ x ∈ m, M.reduced a y (some x) else 1 := by
    by_cases hy : y ∈ K
    · simp only [options,f,if_pos hy]
      rw [sum_image (fun _ _ _ _ e => Option.some_injective _ e)]
    simp [options,f,hy]
  simp_rw [atY]
  rw [prod_ite_mem,univ_inter]
  exact prod_le_prod (fun y _ => sum_nonneg fun x _ => reduced_nonneg h a1 y _) cap
end

section
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
  {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ} {I : Finset ρ}

variable {a d : ι → ℚ} {m K D W : Finset ι} {g : ι → Option ι}

def keep (W : Finset ι) (g : ι → Option ι) (y : ι) := if y ∈ W then g y else none

def remaining (K D : Finset ι) (g : ι → Option ι) :=
  K.filter fun y => ∀ x, g y = some x → x ∉ D

def injections (m W : Finset ι) := univ.filter (Fixed m W)

theorem Fixed.decompose (hg : Fixed m K g) (e : remaining K D g = W) :
    (keep W g,keep (K \ W) g) ∈ injections (m \ D) W ×ˢ choices (m ∩ D) (K \ W) := by
  subst W
  rw [mem_product, injections, mem_filter, choices, Fintype.mem_piFinset]
  refine ⟨⟨mem_univ _,?_,?_,?_⟩,?_⟩
  · intro y
    by_cases hy : y ∈ remaining K D g
    · simp [keep,hy,(hg.1 y).mpr (mem_filter.mp hy).1]
    simp [keep,hy]
  · intro y x ex
    dsimp only [keep] at ex
    split at ex
    · rename_i hy
      exact mem_sdiff.mpr ⟨hg.2.1 _ _ ex,(mem_filter.mp hy).2 x ex⟩
    contradiction
  · intro y z x ey ez
    dsimp only [keep] at ey ez
    split at ey <;> split at ez <;> first | contradiction | exact hg.2.2 _ _ _ ey ez
  · intro y
    dsimp only [options,keep]
    split
    · rename_i hy
      obtain ⟨hk,out⟩ := mem_sdiff.mp hy
      obtain ⟨x,ex⟩ := Option.ne_none_iff_exists'.mp ((hg.1 y).mpr hk)
      have xd : x ∈ D := by
        by_contra hn
        exact out (mem_filter.mpr ⟨hk,fun z ez => by
          rw [ex] at ez
          exact (Option.some_injective _ ez) ▸ hn⟩)
      exact mem_image.mpr ⟨x,mem_inter.mpr ⟨hg.2.1 _ _ ex,xd⟩,ex.symm⟩
    exact mem_singleton_self _

omit [Fintype ι] in
theorem Fixed.unique {g' : ι → Option ι} (hg : Fixed m K g) (hg' : Fixed m K g')
    (eq : (keep W g,keep (K \ W) g) = (keep W g',keep (K \ W) g')) : g = g' := by
  funext y
  by_cases hy : y ∈ K
  · by_cases hw : y ∈ W
    · simpa [keep,hw] using congrFun (Prod.mk.inj eq).1 y
    simpa [keep,hy,hw] using congrFun (Prod.mk.inj eq).2 y
  exact (not_ne_iff.mp (mt (hg.1 y).mp hy)).trans (not_ne_iff.mp (mt (hg'.1 y).mp hy)).symm
end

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

end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
