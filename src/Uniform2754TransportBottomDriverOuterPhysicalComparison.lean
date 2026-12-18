import Uniform2754TransportBottomDriverOuterPhysicalAccount
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open Projection _root_.Alias29.TableRun
open _root_.Uniform2754.Compiler.Tape.Outer

namespace JointServices
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Family)
variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, (Fresh.plan (x k) e).Inputs ((p k e.1).scene (fail k)).game r H)
def coinLaw (k : K) := Fresh.outerLaw (ξ k) (p k) (fail k)
def records (k : K) := Fresh.book (p k) (fail k) (x k) (a k)
def base (k : K) (e : E × FibTab) := p k e.1
variable (amount gap raw : K → ℝ≥0∞) (b : K → ℚ)

theorem calibrated
    (env : ∀ k h, Fresh.Environment (ξ k) (p k) (fail k) (x k) (a k) (amount k) (raw k) (b k) h)
    (debit : ∀ k, usable (fail k) → ENNReal.ofReal (Fresh.retryShare Q (b k) : ℝ) + raw k ≤ gap k)
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1) :
    Comparison fail (law (coinLaw ξ fail p) Q) (values (basisValue (base p)) Q)
      (driver Q (families Q (records fail p Q x a))) (fun _ _ => 0) Q amount gap := by
  let A := records fail p Q x a
  let μ := coinLaw ξ fail p
  have pass (k : K) (ok : usable (fail k)) (z : ℚ) (c : (A k).audit.amount (μ k) ≤ z + (A k).actual (μ k)) :
      amount k ≤ ENNReal.ofReal (z:ℝ) + gap k := by
    obtain ⟨dc,side⟩ := Fresh.account (ξ k) (p k) (fail k) (x k) (a k) (env k ok)
    have t : (A k).audit.amount (μ k) ≤ z + Fresh.retryShare Q (b k) :=
      c.trans (add_le_add le_rfl side)
    refine dc.trans ?_
    have u := ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr t :
      ((A k).audit.amount (μ k):ℝ) ≤ ((z + Fresh.retryShare Q (b k):ℚ):ℝ))
    rw [Rat.cast_add] at u
    refine (add_le_add (u.trans ENNReal.ofReal_add_le) (le_refl (raw k))).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl (debit k ok)
  refine ⟨?_,?_,other⟩
  · intro L hl w k h
    have ok : usable (fail k) := by unfold strong at h; unfold usable; omega
    apply pass k ok
    have quote := (A k).pays (μ k) L w hl
    have eq : (A k).game = (fun e => (postedMasked (basisValue (base p) k e) (fail k) h).game) :=
      funext fun e => (p k e.1).main_game _ h
    rw [eq] at quote
    exact quote
  intro w k ns h
  apply pass k h
  simp only [rareCost,pow_zero,sub_self,add_zero]
  have quote := (A k).pays (μ k) (2^40) w (.inl rfl)
  have eq : (A k).game = (fun e => Wide.Scan2754.game (Wide.data h) (basisValue (base p) k e)) :=
    funext fun e => (p k e.1).rare_game _ ns h
  rw [eq] at quote
  exact quote
#print axioms calibrated
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
