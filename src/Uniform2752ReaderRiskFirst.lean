import Uniform2752ReaderRiskCount

/-! Reduce any repeat to equality from distinct inputs, with no
conditioning on the absence of previous equalities. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk
open Finset
open Short2755.Windows (floorQ)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 2000

variable {W : Type} {w : Width}

theorem earliest (equal sameInput : w.Test → Prop)
    (prior : ∀ t, sameInput t → ∃ u, Width.stage u < Width.stage t ∧ equal u)
    (occurs : ∃ t, equal t) : ∃ t, equal t ∧ ¬ sameInput t := by
  obtain ⟨i,h⟩ := occurs
  have ne : (univ.filter equal).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨t,ht,least⟩ := exists_min_image (univ.filter equal) Width.stage ne
  refine ⟨t,(mem_filter.mp ht).2,fun e => ?_⟩
  obtain ⟨u,lt,hu⟩ := prior t e
  exact (not_lt_of_ge (least u (mem_filter.mpr ⟨mem_univ _,hu⟩))) lt

theorem repeat_bound (s : Finset W) (event : W → Prop)
    (equal sameInput : W → w.Test → Prop)
    (cover : ∀ z ∈ s, event z → ∃ t, equal z t)
    (prior : ∀ z ∈ s, ∀ t, sameInput z t → ∃ u, Width.stage u < Width.stage t ∧ equal z u)
    (single : ∀ t, (∑ z ∈ s, ind (equal z t ∧ ¬ sameInput z t)) ≤ s.card * floorQ) :
    (∑ z ∈ s, ind (event z)) ≤ s.card * (w.budget * floorQ) := by
  let cost := fun t z => ind (equal z t ∧ ¬ sameInput z t)
  have pw (z : W) (hz : z ∈ s) : ind (event z) ≤ ∑ t, cost t z := by
    by_cases e : event z
    · obtain ⟨t,h⟩ := earliest (equal z) (sameInput z) (prior z hz) (cover z hz e)
      refine le_trans ?_ (single_le_sum (f := fun t => cost t z) (fun _ _ => ind_nn _) (mem_univ t))
      simp [cost, ind, e, h.1, h.2]
    · rw [show ind (event z) = 0 by simp [ind,e]]
      exact sum_nonneg fun _ _ => ind_nn _
  refine (sum_le_sum pw).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun t _ => single t).trans ?_
  rw [sum_const, card_univ, Width.tests, nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk
