import Uniform2754TransportBottomDriverOuterMeterAudit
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
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Audit line)
variable {K E I : Type} [Fintype E] [Fintype I] (ξ : K → Law E) (fail : K → Failures)
   (v : K → E → Input) (Q : ℕ) (a : K → Audit E I Q)
def values (k : K) (j : Coin E Q) := v k j.1.1
def bills (k : K) := (a k).amount (ξ k)
def residual (k : K) := (a k).fee (ξ k)
def driver (k : K) := (a k).driver
def law (k : K) := coins (ξ k) Q
variable (n : K → Coin E Q → ℕ) (amount gap raw : K → ℝ≥0∞) (side : K → ℚ)

theorem compare
    (decomp : ∀ k, amount k ≤ ENNReal.ofReal (bills ξ Q a k : ℝ) + raw k)
    (debit : ∀ k, ENNReal.ofReal (side k : ℝ) + raw k ≤ gap k)
    (main : ∀ L, Stopped.permitted (Q-2) L → ∀ k (h : strong (fail k)),
      (a k).rated (fun e => (postedMasked (v k e) (fail k) h).game) L ∧ residual ξ Q a k ≤ side k)
    (rare : ∀ k, ¬strong (fail k) → ∀ h : usable (fail k),
      (a k).rated (fun e => Wide.Scan2754.game (Wide.data h) (v k e)) (2^40) ∧
      residual ξ Q a k ≤ side k + (law ξ Q k).ev (fun j =>
          1 - (Wide.Scan2754.tries h (values v Q k j).t)^(n k j)))
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1) :
    Comparison fail (law ξ Q) (values v Q) (driver Q a) n Q amount gap := by
  have pass (k : K) (x : ℚ) (h : bills ξ Q a k ≤ x + side k) :
      amount k ≤ ENNReal.ofReal (x:ℝ) + gap k := by
    refine (decomp k).trans ?_
    have u := ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr h : (bills ξ Q a k:ℝ) ≤ ((x + side k:ℚ):ℝ))
    rw [Rat.cast_add] at u
    refine (add_le_add (u.trans ENNReal.ofReal_add_le) (le_refl (raw k))).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl (debit k)
  refine ⟨?_,?_,other⟩
  · intro L hl w k h
    obtain ⟨p,c⟩ := main L hl k h
    apply pass
    exact ((a k).covered (ξ k) _ L w p).trans (add_le_add le_rfl c)
  intro w k ns h
  obtain ⟨p,c⟩ := rare k ns h
  apply pass
  rw [rareCost,RootGame.add,add_assoc,add_comm _ (side k)]
  exact ((a k).covered (ξ k) _ _ w p).trans (add_le_add le_rfl c)
#print axioms compare
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
