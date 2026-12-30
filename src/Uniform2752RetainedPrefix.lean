import Uniform2752RetainedContact

/-! RetainedPrefix2752. Prefix bounds for records whose future label
requests may depend on earlier choices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
variable {I Y L C S : Type} [Fintype L] [DecidableEq L] {ok : S → Prop}

def projection (tape : I → L → Y) (D : Finset I) (l : L) := D.image fun i => tape i l

theorem project_subset (tape : I → L → Y) {D E : Finset I} (sub : D ⊆ E) (l : L) :
    projection tape D l ⊆ projection tape E l := image_subset_image sub

theorem leaves [Fintype Y] (tape : I → L → Y) (μ : L → Y → ℚ)
    (pos : ∀ l y, 0 ≤ μ l y) (D : Finset I) (inj : Set.InjOn tape ↑D)
    (M : L → ℚ) (bound : ∀ l, ∑ y ∈ projection tape D l, μ l y ≤ M l) :
    (∑ i ∈ D, ∏ l, μ l (tape i l)) ≤ ∏ l, M l := by
  have sub : D.image tape ⊆ Fintype.piFinset (projection tape D) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact Fintype.mem_piFinset.mpr fun l => mem_image_of_mem _ hi
  calc
    _ = ∑ v ∈ D.image tape, ∏ l, μ l (v l) := (sum_image inj).symm
    _ ≤ ∑ v ∈ Fintype.piFinset (projection tape D), ∏ l, μ l (v l) :=
      sum_le_sum_of_subset_of_nonneg sub fun v _ _ => prod_nonneg fun l _ => pos l _
    _ ≤ ∏ l, M l := by
      rw [← prod_univ_sum (projection tape D) μ]
      exact prod_le_prod (fun l _ => sum_nonneg fun y _ => pos l y) (fun l _ => bound l)

def charged (M : L → ℚ) (l : L) (a : ℚ) : L → ℚ :=
  fun u => M u * if u = l then a else 1

theorem prod_charged (M : L → ℚ) (l : L) (a : ℚ) :
    (∏ u, charged M l a u) = (∏ u, M u) * a := by
  unfold charged
  rw [prod_mul_distrib]
  simp

structure Law (L Y C : Type) where
  μ : L → Y → ℚ
  pos : ∀ l y, 0 ≤ μ l y
  cap : L → C → Finset Y → ℚ → Prop
  restrict : ∀ l c M D E, D ⊆ E → cap l c E M → cap l c D M
  total : ∀ l c M D, cap l c D M → ∑ y ∈ D, μ l y ≤ M

variable (A : Law L Y C) (tape : I → L → Y)

def follows : List (Layer S L ok) → S → (L → C) → Finset I → Prop
  | [], _, _, D => Set.InjOn tape ↑D
  | a :: rest, s, b, D =>
    ∃ pick : I → L, ∀ l, let E := D.filter fun i => pick i = l
      (a.weight s l = 0 → E = ∅) ∧
      (a.weight s l ≠ 0 → ∃ c,
        (∀ M, A.cap l (b l) (projection tape D l) M →
          A.cap l c (projection tape E l) (M * a.weight s l)) ∧
        follows rest (a.next s l) (Function.update b l c) E)

theorem adaptive [Fintype Y] (xs : List (Layer S L ok)) (s : S) (hs : ok s)
    (b : L → C) (D : Finset I) (M : L → ℚ)
    (cap : ∀ l, A.cap l (b l) (projection tape D l) (M l))
    (trace : follows A tape xs s b D) :
    (∑ i ∈ D, ∏ l, A.μ l (tape i l)) ≤ (∏ l, M l) * suffix xs s := by
  induction xs generalizing s b D M with
  | nil =>
    rw [suffix,mul_one]
    rw [follows] at trace
    exact leaves tape A.μ A.pos D trace M fun l => A.total l _ _ _ (cap l)
  | cons a rest ih =>
    rw [follows] at trace
    obtain ⟨pick,h⟩ := trace
    have mem : ∀ i ∈ D, pick i ∈ univ := fun i _ => mem_univ _
    rw [← sum_fiberwise_of_maps_to mem (fun i => ∏ l, A.μ l (tape i l)),suffix,mul_sum]
    refine sum_le_sum fun l _ => ?_
    obtain ⟨zero,step⟩ := h l
    by_cases live : a.weight s l = 0
    · rw [zero live,sum_empty,live,zero_mul,mul_zero]
    obtain ⟨c,move,tail⟩ := step live
    rw [← mul_assoc,← prod_charged]
    refine ih _ (a.advance s hs l live) _ _ _ ?_ tail
    intro u
    by_cases same : u = l
    · subst u
      rw [Function.update_self,charged,if_pos rfl]
      exact move _ (cap l)
    rw [Function.update_of_ne same,charged,if_neg same,mul_one]
    exact A.restrict _ _ _ _ _ (project_subset tape (filter_subset _ _) u) (cap u)

#print axioms adaptive
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
