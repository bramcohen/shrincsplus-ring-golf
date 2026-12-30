import Uniform2752LargeSweepFlat

/-! Collapse repeated choices of the same monomial. The weight of
each fibre is bounded by the product of the corresponding coefficients.
The order conditions refer only to selections that actually occur. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {X I Y : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
    (E : X → X → Prop) (v : I → Root X)

def compatible (s : I → Finset X) : List I → Prop
  | [] => True
  | i :: is => let B := is.toFinset.biUnion s
               Disjoint B (s i) ∧ outward E (s i) (B ∪ s i) ∧ compatible s is

variable (s : Y → I → Finset X) (w : Y → ℚ)

theorem integrate_choices (is : List I) (D : Finset Y) (C : ℚ)
    (F : Finset X → ℚ) (nd : is.Nodup) (hn : ∀ A, 0 ≤ F A)
    (ok : ∀ y ∈ D, compatible E (s y) is)
    (cell : ∀ p : I → Finset X, (∑ y ∈ D with ∀ i ∈ is, s y i = p i, w y) ≤
      C * ∏ i ∈ is.toFinset, (v i).coeff (p i)) :
    (∑ y ∈ D, w y * F (is.toFinset.biUnion (s y))) ≤
      C * integrate E (is.map v) F := by
  induction is generalizing D C F with
  | nil =>
    have h : (∑ y ∈ D, w y) ≤ C := by simpa using cell (fun _ => ∅)
    simpa [integrate,← sum_mul] using mul_le_mul_of_nonneg_right h (hn ∅)
  | cons i is ih =>
    obtain ⟨absent,nd'⟩ := List.nodup_cons.mp nd
    have part (y) (_ : y ∈ D) : s y i ∈ (univ : Finset (Finset X)) := mem_univ _
    rw [← sum_fiberwise_of_maps_to part,List.map_cons,integrate,mul_sum]
    refine sum_le_sum fun U _ => ?_
    let D' := D.filter fun y => s y i = U
    let G : Finset X → ℚ := fun B =>
      if Disjoint B U ∧ outward E U (B ∪ U) then F (B ∪ U) else 0
    rw [← mul_assoc]
    refine le_trans ?_ (ih D' (C * (v i).coeff U) G nd' ?_ ?_ ?_)
    · refine le_of_eq (sum_congr rfl fun y hy => ?_)
      obtain ⟨hd,hU⟩ := mem_filter.mp hy
      have h := ok y hd
      rw [compatible] at h
      dsimp only [G]
      rw [List.toFinset_cons,biUnion_insert,← hU,if_pos ⟨h.1,h.2.1⟩,union_comm]
    · intro A
      unfold G
      split
      · exact hn _
      exact le_rfl
    · intro y hy
      exact (ok y (mem_filter.mp hy).1).2.2
    intro p
    have eq : D'.filter (fun y => ∀ z ∈ is, s y z = p z) =
        D.filter (fun y => ∀ z ∈ i :: is, s y z = Function.update p i U z) := by
      ext y
      simp only [D',mem_filter,List.forall_mem_cons,Function.update_self,and_assoc]
      refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun z =>
        forall_congr' fun hz => ?_
      rw [Function.update_of_ne (show z ≠ i from fun e => absent (e ▸ hz))]
    rw [eq]
    have h := cell (Function.update p i U)
    rw [List.toFinset_cons,prod_insert (by simpa using absent),Function.update_self,
      ← mul_assoc] at h
    refine h.trans_eq (congrArg (_ * ·) (prod_congr rfl fun z hz => ?_))
    rw [Function.update_of_ne (show z ≠ i from fun e => absent (e ▸ List.mem_toFinset.mp hz))]

#print axioms integrate_choices
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
