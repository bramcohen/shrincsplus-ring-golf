import Uniform2754TransportBottomDriverOuterMeterProgram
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
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Family Network)
variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, (x k e).Record ((p k e).scene (fail k)).game r H)
variable (n : K → Coin E Q → ℕ) (amount gap raw : K → ℝ≥0∞) (side : K → ℚ)
theorem reduced
    (decomp : ∀ k, amount k ≤ ENNReal.ofReal (bills ξ Q (families Q (portfolio fail p Q x a)) k : ℝ) + raw k)
    (debit : ∀ k, ENNReal.ofReal (side k : ℝ) + raw k ≤ gap k)
    (main : ∀ k, strong (fail k) → (portfolio fail p Q x a k).actual (ξ k) ≤ side k)
    (rare : ∀ k, ¬strong (fail k) → ∀ h : usable (fail k),
      (portfolio fail p Q x a k).actual (ξ k) ≤ side k + (law ξ Q k).ev (fun j =>
          1 - (Wide.Scan2754.tries h (values (basisValue p) Q k j).t)^(n k j)))
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1) :
    Comparison fail (law ξ Q) (values (basisValue p) Q) (driver Q (families Q (portfolio fail p Q x a))) n Q amount gap := by
  have pass (k : K) (z : ℚ) (h : bills ξ Q (families Q (portfolio fail p Q x a)) k ≤ z + side k) :
      amount k ≤ ENNReal.ofReal (z:ℝ) + gap k := by
    refine (decomp k).trans ?_
    have u := ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr h : (bills ξ Q (families Q (portfolio fail p Q x a)) k:ℝ) ≤ ((z + side k:ℚ):ℝ))
    rw [Rat.cast_add] at u
    refine (add_le_add (u.trans ENNReal.ofReal_add_le) (le_refl (raw k))).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl (debit k)
  refine ⟨?_,?_,other⟩
  · intro L hl w k h
    apply pass
    have quote := (portfolio fail p Q x a k).pays (ξ k) L w hl
    have eq : (portfolio fail p Q x a k).game = (fun e => (postedMasked (basisValue p k e) (fail k) h).game) :=
      funext fun e => (p k e).main_game _ h
    rw [eq] at quote
    exact quote.trans (add_le_add le_rfl (main k h))
  intro w k ns h
  apply pass
  rw [rareCost,RootGame.add,add_assoc,add_comm _ (side k)]
  have quote := (portfolio fail p Q x a k).pays (ξ k) (2^40) w (.inl rfl)
  have eq : (portfolio fail p Q x a k).game = (fun e => Wide.Scan2754.game (Wide.data h) (basisValue p k e)) :=
    funext fun e => (p k e).rare_game _ ns h
  rw [eq] at quote
  exact quote.trans (add_le_add le_rfl (rare k ns h))
#print axioms reduced
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
