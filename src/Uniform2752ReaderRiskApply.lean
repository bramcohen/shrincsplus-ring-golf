import Uniform2752ReaderRiskException
import Uniform2752ReaderRiskProjection
import Uniform2752ReaderRiskSingle
import Uniform2752ReaderRiskStages

/-! Specialize the population estimate to the ordered menus. The local
inputs are the two preimage bounds, the distinct-argument tail bound,
and the joint laws after fixing the opposite quarter. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk
open Finset
open Short2755.Windows (floorQ)
open Uniform2754.Menu (Label mass)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2000

variable {Z P : Type}

inductive Comparison (s : Finset Z) (event : Z → Prop) : Prop
  | nonce (obs : Z → Label × Label) (law : JointLaw s obs mass mass)
      (agree : ∀ z ∈ s, event z ↔ (obs z).1 = (obs z).2)
  | mapped {A : Type} [Fintype A] [DecidableEq A] (obs : Z → A × A)
      (u v : A → ℚ) (F : A → Label) (law : JointLaw s obs u v)
      (agree : ∀ z ∈ s, event z ↔ (obs z).1 ≠ (obs z).2 ∧ F (obs z).1 = F (obs z).2)
      (cap : weight u v (fun a => a.1 ≠ a.2 ∧ F a.1 = F a.2) ≤ floorQ)

theorem Comparison.bound {s : Finset Z} {event : Z → Prop} (h : Comparison s event) :
    (∑ z ∈ s, ind (event z)) ≤ s.card * floorQ := by
  cases h with
  | nonce obs law agree =>
    exact fixed_side s event obs mass mass (fun a => a.1 = a.2) law agree nonce_weight
  | mapped obs u v F law agree cap =>
    exact fixed_side s event obs u v (fun a => a.1 ≠ a.2 ∧ F a.1 = F a.2) law agree cap

variable [Fintype Z] [Fintype P] {T : P → Type} [∀ p, Fintype (T p)]
    [∀ p, DecidableEq (T p)]

abbrev Cases (width : P → Width) := Σ p, (width p).Test × Label × Label

theorem cases_le (width : P → Width) (places : Fintype.card P ≤ 2^37) :
    Fintype.card (Cases width) ≤ 2^320 := by
  unfold Cases
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _p : P, 119808 * ((2^121 * 131) * (2^121 * 131)) := by
      refine sum_le_sum fun p _ => ?_
      rw [Fintype.card_prod, Width.tests]
      simp only [Fintype.card_prod, Label, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (width p).budget_le
    _ = Fintype.card P * (119808 * ((2^121 * 131) * (2^121 * 131))) := by
      rw [sum_const,card_univ,smul_eq_mul]
    _ ≤ 2^320 := (Nat.mul_le_mul_right _ places).trans (by decide +kernel)

theorem menu_issue (proj : ∀ p, Z → T p) (witness : ∀ p, T p → Prop)
    (width : P → Width) (places : Fintype.card P ≤ 2^37)
    (labels : ∀ p, Z → Width.Labels (width p) Label)
    (I bad : Z → Prop) (left right both : Cases width → Z → Prop)
    (fixed : ∀ p z v, proj p z = proj p v → (bad z ↔ bad v))
    (exception : ∀ z, bad z → ∃ c, left c z ∨ right c z ∨ both c z)
    (hl : ∀ c, (∑ z, ind (left c z)) ≤ Fintype.card Z * preCost)
    (hr : ∀ c, (∑ z, ind (right c z)) ≤ Fintype.card Z * preCost)
    (hb : ∀ c, (∑ z, ind (both c z)) ≤ Fintype.card Z * pairCost)
    (cover : ∀ z, I z → ¬ bad z →
      ∃ p, witness p (proj p z) ∧ ∃ i, Width.equal (labels p z) i)
    (side : ∀ p, (width p).Test → Z → Label × Label)
    (localLaw : ∀ p t, witness p t →
      let s := univ.filter (fun z => proj p z = t)
      (∀ z ∈ s, ¬ bad z) → ∀ i b,
      let r := s.filter (fun z => side p i z = b)
      r.Nonempty → Comparison r (fun z =>
        Width.equal (labels p z) i ∧ ¬ Width.same (labels p z) i)) :
    (∑ z, ind (I z)) ≤ (Fintype.card Z : ℚ) / 2^1500 +
      119808 * floorQ * ∑ z, ∑ p, ind (witness p (proj p z)) := by
  have rare := exception_total bad left right both (cases_le width places) exception hl hr hb
  refine projected_issue proj witness width (fun p z => Width.equal (labels p z))
    (fun p z => Width.same (labels p z)) I bad fixed rare cover
    (fun p z => Width.prior (labels p z)) ?_
  intro p t ht s good i
  refine average_side s _ (side p i) ?_
  intro b r ne
  exact (localLaw p t ht good i b ne).bound

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk
