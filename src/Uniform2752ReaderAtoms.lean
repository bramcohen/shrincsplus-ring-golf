import Uniform2752ReaderHistogram
import Uniform2752ReaderCalm

/-! Local counting test for a tag. Every copy uses the same three
reader inputs that the bound tests, including the original fair tape.
The scalar cost on any copy may be smaller than the exact terminal bill. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open _root_.Alias29.U2754.Digest (Answer)
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

theorem atom_payment {A Y : Type} [Fintype A] [Fintype Y] [DecidableEq Y]
    (copies : Finset A) (obs : A → Y) (pay : A → ℚ)
    (den : ℚ) (hd : 0 < den) (w : ℝ≥0∞) (law : ProbComp Y) (bill : Y → ℝ≥0∞)
    (count : ∀ y, castQ (((copies.filter fun i => obs i = y).card : ℚ) / den) ≤
      w * Pr[= y | law])
    (cost : ∀ i ∈ copies, castQ (pay i) ≤ bill (obs i)) :
    castQ ((∑ i ∈ copies, pay i) / den) ≤ w * expectedValue law bill := by
  have scale (t : ℚ) : castQ (t / den) = castQ den⁻¹ * castQ t := by
    unfold castQ
    rw [div_eq_inv_mul, Rat.cast_mul, ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (inv_nonneg.mpr hd.le))]
  rw [scale, expectedValue_def, tsum_fintype, mul_sum]
  refine le_trans (mul_le_mul' le_rfl (cast_sum_le pay copies)) ?_
  rw [← sum_fiberwise (s := copies) (g := obs), mul_sum]
  refine sum_le_sum fun y _ => ?_
  let group := copies.filter fun i => obs i = y
  have h : (∑ i ∈ group, castQ (pay i)) ≤ ∑ _i ∈ group, bill y := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨mem, eq⟩ := mem_filter.mp hi
    exact (cost i mem).trans_eq (congrArg bill eq)
  refine (mul_le_mul' le_rfl h).trans ?_
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
  have c := count y
  rw [scale] at c
  have e : castQ (group.card : ℚ) = group.card := by
    simp only [castQ, Rat.cast_natCast, ENNReal.ofReal_natCast]
  rw [← e]
  exact mul_le_mul' c le_rfl

variable {q : ℕ}
abbrev ReaderAtom (q : ℕ) := Starts × DigTab × Tape q

def atomLaw (q : ℕ) (g : Game Answer) (dd : ProbComp (Option Answer)) :
    ProbComp (ReaderAtom q) :=
  tab (fun _ : ShrincsGolf.Message => (config g).r0Dist) >>= fun r =>
  tab (fun _ : Salt × ShrincsGolf.Message => dd) >>= fun H =>
  Counter92.uniform (Uniform2754.Compiler.Tape q) >>= fun d => pure (r,H,d)

theorem tape_mean (f : Tape q → ℝ≥0∞) :
    expectedValue (Counter92.uniform (Uniform2754.Compiler.Tape q)) f = avg (fair q) f := by
  rw [expectedValue_def, tsum_fintype, avg]
  refine sum_congr rfl fun i _ => ?_
  rw [Counter92.uniform, @probOutput_uniformSample _ (SampleableType.ofFintype (Tape q))]
  simp only [fair, Rat.cast_inv, Rat.cast_natCast, ENNReal.ofReal_inv_of_pos
    (show (0:ℝ) < Fintype.card (Tape q) by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_natCast, mul_comm]

def ServiceTag.bill (s : ServiceTag q) (g : Game Answer) (u : ReaderAtom q) :=
  s.terminalPay u.2.2 (erun (config g) u.1 u.2.1 (s.player u.2.2) q (2^40) emptyCore).1 g

theorem ServiceTag.bill_mean (s : ServiceTag q) (g : Game Answer)
    (dd : ProbComp (Option Answer)) (calm : s.Calm) :
    expectedValue (atomLaw q g dd) (s.bill g) = s.rest g dd := by
  rw [s.rest_tables g dd (s.silent calm)]
  simp only [atomLaw, expectedValue_bind, expectedValue_pure, tape_mean, ServiceTag.bill]

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
