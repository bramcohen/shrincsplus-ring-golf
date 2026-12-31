import Uniform2752ReaderRiskFirst
import Uniform2752ReaderPopulationRisk

/-! Pass the first-equality bound to the full issue count. Only the
projection at the place being charged is fixed. Good and witness
membership are constant on that projection. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk
open Finset
open Short2755.Windows (floorQ)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

variable {Z P : Type} [Fintype Z] [Fintype P]
    {T : P → Type} [∀ p, Fintype (T p)] [∀ p, DecidableEq (T p)]

theorem projected_issue (proj : ∀ p, Z → T p) (witness : ∀ p, T p → Prop)
    (width : P → Width) (equal sameInput : ∀ p, Z → (width p).Test → Prop)
    (I bad : Z → Prop)
    (fixed : ∀ p z v, proj p z = proj p v → (bad z ↔ bad v))
    (rare : (∑ z, ind (bad z)) ≤ (Fintype.card Z : ℚ) / 2^1500)
    (cover : ∀ z, I z → ¬ bad z → ∃ p, witness p (proj p z) ∧ ∃ i, equal p z i)
    (prior : ∀ p z i, sameInput p z i →
      ∃ j, Width.stage j < Width.stage i ∧ equal p z j)
    (single : ∀ p t, witness p t →
      let s := univ.filter (fun z => proj p z = t)
      (∀ z ∈ s, ¬ bad z) → ∀ i,
      (∑ z ∈ s, ind (equal p z i ∧ ¬ sameInput p z i)) ≤ s.card * floorQ) :
    (∑ z, ind (I z)) ≤ (Fintype.card Z : ℚ) / 2^1500 +
      119808 * floorQ * ∑ z, ∑ p, ind (witness p (proj p z)) := by
  let hit := fun p z => ¬ bad z ∧ witness p (proj p z) ∧ ∃ i, equal p z i
  refine Population.issue_total proj witness I bad hit ?_ rare ?_
  · intro z h
    by_cases b : bad z
    · exact .inl b
    obtain ⟨p,w⟩ := cover z h b
    exact .inr ⟨p,b,w⟩
  · intro p t
    let s := univ.filter (fun z => proj p z = t)
    change (∑ z ∈ s, ind (hit p z)) ≤ s.card * (119808 * floorQ * ind (witness p t))
    by_cases fires : ∃ z ∈ s, hit p z
    · obtain ⟨v,hv,good,w,_⟩ := fires
      have pv := (mem_filter.mp hv).2
      rw [pv] at w
      have clean (z : Z) (hz : z ∈ s) : ¬ bad z :=
        fun b => good ((fixed p z v ((mem_filter.mp hz).2.trans pv.symm)).mp b)
      have h := repeat_bound s (hit p) (equal p) (sameInput p) (fun _ _ e => e.2.2)
        (fun z _ => prior p z) (single p t w clean)
      rw [show ind (witness p t) = 1 by simp [ind,w], mul_one]
      have size : ((width p).budget : ℚ) ≤ 119808 := by exact_mod_cast (width p).budget_le
      exact h.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right size (by decide +kernel)) (Nat.cast_nonneg _))
    · have zero : (∑ z ∈ s, ind (hit p z)) = 0 :=
        sum_eq_zero fun z hz => if_neg fun e => fires ⟨z,hz,e⟩
      rw [zero]
      exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by decide +kernel) (ind_nn _))

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk
