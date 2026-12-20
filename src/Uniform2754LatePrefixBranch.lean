import Uniform2754LatePrefixSlice
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat

/-! The child satisfying a trace may depend on both that trace and
the sample. No injectivity of the choice of child is needed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical

theorem exchange_list {I A : Type} (s : Finset I) (l : List A) (g : A → I → ℚ) :
    (l.map fun a => ∑ i ∈ s, g a i).sum = ∑ i ∈ s, (l.map fun a => g a i).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]

theorem one_branch {A : Type} (l : List A) (p : A → Prop) (w : ℚ)
    (nn : 0 ≤ w) (hit : ∃ a ∈ l, p a) :
    w ≤ (l.map fun a => if p a then w else 0).sum := by
  induction l with
  | nil => simp at hit
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    by_cases ok : p a
    · rw [if_pos ok]
      apply le_add_of_nonneg_right
      apply List.sum_nonneg
      intro v h
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
      split <;> first | exact nn | exact le_rfl
    · rw [if_neg ok,zero_add]
      apply ih
      obtain ⟨b,h,hb⟩ := hit
      exact ⟨b,(List.mem_cons.mp h).resolve_left (fun e => ok (e ▸ hb)),hb⟩

theorem branch_cover {I A : Type} [Fintype I] (l : List A)
    (parent : I → Prop) (child : A → I → Prop) (w : I → ℚ)
    (nn : ∀ i, 0 ≤ w i)
    (hit : ∀ i, 0 < w i → parent i → ∃ a ∈ l, child a i) :
    (∑ i, if parent i then w i else 0) ≤
      (l.map fun a => ∑ i, if child a i then w i else 0).sum := by
  rw [exchange_list]
  apply sum_le_sum
  intro i _
  by_cases pos : 0 < w i ∧ parent i
  · rw [if_pos pos.2]
    exact one_branch l (fun a => child a i) _ (nn i) (hit i pos.1 pos.2)
  · have z : (if parent i then w i else 0) ≤ 0 := by
      split
      · rename_i h
        exact le_of_not_gt fun e => pos ⟨e,h⟩
      · exact le_rfl
    refine z.trans (List.sum_nonneg ?_)
    intro v h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    split
    · exact nn i
    · exact le_rfl

#print axioms branch_cover
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
