import Uniform2752LargeFirstReadAcquire
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [DecidableEq X] [Fintype X] {R T : Finset X}

def assigned (R T : Finset X) :=
  (matchings R).filter fun f => residual R f = T

theorem off_iff {f : ↥R → Option X} (hf : f ∈ assigned R T) (z : ↥R) :
    f z = none ↔ z.val ∈ T := by
  rw [← (mem_filter.mp hf).2,residual,mem_filter]
  exact ⟨fun h => ⟨z.property,fun _ => h⟩,fun h => h.2 z.property⟩

def source (f : ↥R → Option X) (y : ↥(R \ T)) : X :=
  (f ⟨y.val,(mem_sdiff.mp y.property).1⟩).getD y.val

theorem at_source {f : ↥R → Option X} (hf : f ∈ assigned R T) (y : ↥(R \ T)) :
    f ⟨y.val,(mem_sdiff.mp y.property).1⟩ = some (source f y) := by
  unfold source
  cases eq : f ⟨y.val,(mem_sdiff.mp y.property).1⟩ with
  | none => exact ((mem_sdiff.mp y.property).2 ((off_iff hf _).mp eq)).elim
  | some => rfl

theorem source_unique {f : ↥R → Option X} (hf : f ∈ assigned R T) :
    Function.Injective (source (T := T) f) := by
  intro a b eq
  have h := at_source hf a
  rw [eq] at h
  have same := (mem_filter.mp (mem_filter.mp hf).1).2 _ _ _ h (at_source hf b)
  exact Subtype.ext (congrArg (fun z : ↥R => z.val) same)

theorem source_inj : Set.InjOn (source (R := R) (T := T)) ↑(assigned R T) := by
  intro f hf g hg eq
  funext z
  by_cases mem : z.val ∈ T
  · exact ((off_iff hf z).mpr mem).trans ((off_iff hg z).mpr mem).symm
  let y : ↥(R \ T) := ⟨z.val,mem_sdiff.mpr ⟨z.property,mem⟩⟩
  exact (at_source hf y).trans ((congrArg some (congrFun eq y)).trans (at_source hg y).symm)

theorem edges_source {f : ↥R → Option X} (hf : f ∈ assigned R T) (e : X → X → ℚ) :
    edges e R f = ∏ y : ↥(R \ T), e (source f y) y.val := by
  let g (z : X) := if h : z ∈ R then choice (fun _ => (1:ℚ)) (fun x y => e x y) z (f ⟨z,h⟩) else 1
  have eq : edges e R f = ∏ z ∈ R, g z := by
    rw [edges,← prod_attach R]
    refine prod_congr rfl fun z _ => ?_
    unfold g
    rw [dif_pos z.property]
    change _ = choice (fun _ => (1:ℚ)) (fun x y => e x y) z.val (f z)
    cases f z <;> rfl
  rw [eq,← prod_subset (show R \ T ⊆ R from sdiff_subset) (f := g) (by
    intro z hz bad
    have mem : z ∈ T := by by_contra h; exact bad (mem_sdiff.mpr ⟨hz,h⟩)
    unfold g
    rw [dif_pos hz,(off_iff hf ⟨z,hz⟩).mpr mem]; rfl),← prod_attach]
  refine prod_congr rfl fun z _ => ?_
  unfold g
  rw [dif_pos (mem_sdiff.mp z.property).1,at_source hf z]
  rfl
end
noncomputable section
open Finset
open scoped Classical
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
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
