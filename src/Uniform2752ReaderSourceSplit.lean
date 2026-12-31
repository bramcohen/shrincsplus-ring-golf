import Uniform2752ReaderSource

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Strong2754.Physical (decoderP)
open _root_.Uniform2752.Reader.Prep

theorem split_payment {A Y : Type} [Fintype A] [Fintype Y]
    (copies : Finset A) (pay : A → ℚ) (den : ℚ) (hd : 0 < den)
    (w : ℝ≥0∞) (law : ProbComp Y) (bill : Y → ℝ≥0∞)
    (flow : A → Y → ℝ≥0∞)
    (rows : ∀ i ∈ copies, castQ (pay i) ≠ 0 → castQ den⁻¹ ≤ ∑ y, flow i y)
    (columns : ∀ y, (∑ i ∈ copies, flow i y) ≤ w * Pr[= y | law])
    (cover : ∀ i ∈ copies, ∀ y, flow i y ≠ 0 → castQ (pay i) ≤ bill y) :
    castQ ((∑ i ∈ copies, pay i) / den) ≤ w * expectedValue law bill := by
  have scale (t : ℚ) : castQ (t / den) = castQ den⁻¹ * castQ t := by
    unfold castQ
    rw [div_eq_inv_mul, Rat.cast_mul, ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (inv_nonneg.mpr hd.le))]
  rw [scale, expectedValue_def, tsum_fintype, mul_sum]
  refine le_trans (mul_le_mul' le_rfl (cast_sum_le pay copies)) ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ copies, ∑ y, flow i y * bill y := by
      refine sum_le_sum fun i hi => ?_
      by_cases h : castQ (pay i) = 0
      · rw [h, mul_zero]
        exact zero_le _
      refine (mul_le_mul' (rows i hi h) le_rfl).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun y _ => ?_
      by_cases e : flow i y = 0
      · rw [e, zero_mul, zero_mul]
      exact mul_le_mul' le_rfl (cover i hi y e)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      rw [← sum_mul, ← mul_assoc]
      exact mul_le_mul' (columns y) le_rfl

variable {K Z Ω : Type} [Fintype Z] [DecidableEq K] [Fintype Ω] [Nonempty Ω]
    (F : K → Failures) (T : Tags K Z) (Q : ℕ) (z : Option T.B → Slot (Q-2))
    (hu : ∀ k, T.live k → usable (F k))

def gameAt (b : T.B) :=
  (z (some b)).selected (F (T.tagKey b)) (hu _ (T.tag_live b))

def optionsAt (b : T.B) :=
  decodeLaw (decoderP point2752 (z (some b)).input (F (T.tagKey b)))

theorem source_split (tag : PairGrid Ω → Option T.B) (pay : PairValues Ω)
    (flow : PairGrid Ω → ReaderAtom (Q-2) → ℝ≥0∞)
    (idle : ∀ i, tag i = none → pay i.1 i.2.1 i.2.2 = 0)
    (active : ∀ b, ∃ s, (z (some b)).service = some s ∧ s.Calm ∧
      ∀ i, tag i = some b → ∀ y, flow i y ≠ 0 →
        castQ (pay i.1 i.2.1 i.2.2) ≤ s.bill (gameAt F T Q z hu b) y)
    (rows : ∀ i, castQ (pay i.1 i.2.1 i.2.2) ≠ 0 →
      castQ (((Fintype.card Ω : ℚ) * (2^128 * 2^128))⁻¹) ≤ ∑ y, flow i y)
    (columns : ∀ b y, (∑ i ∈ univ.filter (fun i => tag i = some b), flow i y) ≤
      castQ (T.w b) * Pr[= y | atomLaw (Q-2) (gameAt F T Q z hu b) (optionsAt F T Q z b)]) :
    castQ (gridMean pay) ≤ ∑ b, castQ (T.w b) * restAt F T Q z hu b := by
  refine payment_grid tag pay (fun b => castQ (T.w b)) (restAt F T Q z hu) idle ?_
  intro b
  obtain ⟨s, hs, calm, localPay⟩ := active b
  let g := gameAt F T Q z hu b
  let dd := optionsAt F T Q z b
  have pos : (0:ℚ) < (Fintype.card Ω : ℚ) * (2^128 * 2^128) := by
    have h : 0 < Fintype.card Ω := Fintype.card_pos
    positivity
  have bound := split_payment (univ.filter fun i => tag i = some b)
    (fun i => pay i.1 i.2.1 i.2.2) _ pos (castQ (T.w b)) (atomLaw (Q-2) g dd)
    (s.bill g) flow (fun i _ => rows i) (columns b)
    (fun i hi => localPay i (mem_filter.mp hi).2)
  rw [s.bill_mean g dd calm] at bound
  simp only [restAt, hs]
  exact bound

#print axioms split_payment
#print axioms source_split
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
