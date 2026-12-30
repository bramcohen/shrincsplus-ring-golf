import Uniform2752InteriorHistoryFiber

/-! Carrying survivors requires only fibrewise injectivity of the
suffix code, even when the indexing order depends on the prefix. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000


variable {X Y Z : Type} [Fintype Y]

theorem carry (S : Finset X) (first : X → Y) (rest : X → Z)
    (T : Y → Finset Z) (w : Y → ℚ) (v : Y → Z → ℚ) (cost : X → ℚ) (V : ℚ)
    (inj : ∀ x ∈ S, ∀ y ∈ S, first x = first y → rest x = rest y → x = y)
    (mem : ∀ x ∈ S, rest x ∈ T (first x))
    (pos : ∀ y, 0 ≤ w y) (nn : ∀ y, ∀ z ∈ T y, 0 ≤ v y z)
    (step : ∀ x ∈ S, cost x ≤ w (first x) * v (first x) (rest x))
    (suffix : ∀ y, ∑ z ∈ T y, v y z ≤ V) :
    ∑ x ∈ S, cost x ≤ (∑ y, w y) * V := by
  rw [← sum_fiberwise_of_maps_to (fun x _ => mem_univ (first x)) cost,sum_mul]
  refine sum_le_sum fun y _ => ?_
  let F := S.filter fun x => first x = y
  have unique : Set.InjOn rest F := by
    intro a ha b hb eq
    exact inj a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq
  have sub : F.image rest ⊆ T y := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [← (mem_filter.mp hx).2]
    exact mem x (mem_filter.mp hx).1
  have bound := (sum_le_sum_of_subset_of_nonneg sub
    (fun z hz _ => nn y z hz)).trans (suffix y)
  rw [sum_image unique] at bound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (pos y))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨inS,e⟩ := mem_filter.mp hx
  simpa only [e] using step x inS

theorem rename_sum {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (v : A → ℚ) (w : B → ℚ) (same : ∀ a, v a = w (e a)) :
    ∑ a, v a = ∑ b, w b :=
  Fintype.sum_equiv e v w same

#print axioms carry
#print axioms rename_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
