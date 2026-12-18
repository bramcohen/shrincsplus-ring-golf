import Uniform2754TransportBottomDriverOuterPhysicalBook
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
open ShrincsGolf (Message)
open Projection
namespace Fresh

open ShrincsGolf
open _root_.Uniform2754.Compiler
open _root_.Uniform2754.Menu (Label)
attribute [local irreducible] msg frame tab
variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family)
open _root_.Uniform2754.Compiler.Tape (fair)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer) (x : E → Scene)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Network Family feeMean)
open Physical
variable {Q : ℕ} (p : E → Basis) (f : Failures) (v : E → Dispatch Q)
variable (a : ∀ e r H, (plan v e).Inputs ((p e.1).scene f).game r H)

variable (h : usable f)
include h in
theorem raw_fit (g : E → Starts → Table → Rows → ℚ) (nf : ∀ e r T u, 0 ≤ g e r T u)
    (cover : ∀ e r T, ∀ fib ∈ support (SF (encoded (f:=f) p e)), ∀ H ∈ support (ST (encoded (f:=f) p e)),
      g e r T (combined fib H) ≤ winsAt p f v a ((e,fib),r,H) T) :
    rawAverage ξ (originalScenes (f:=f) p) g ≤ ENNReal.ofReal ((book p f v a).audit.amount (outerLaw ξ p f):ℝ) := by
  rw [expected_charge]
  refine charge_raw ξ _ _ (supply_eq p h) g nf _ ?_ cover
  intro i U
  unfold winsAt Dispatch.reward _root_.Uniform2754.Compiler.Tape.flag
  split <;> decide
theorem side_fit
    (other : E → Starts → Table → _root_.Uniform2754.Compiler.Tape (Q-2) → FibTab → DigTab → ℚ)
    (b : ℚ) (pos : 0 ≤ b)
    (rest : ∀ e r T d, (expectedValue (SF (encoded (f:=f) p e)) fun fib => expectedValue (ST (encoded (f:=f) p e)) fun H =>
      ENNReal.ofReal (other e r T d fib H : ℝ)) ≤ ENNReal.ofReal (b:ℝ))
    (due : ∀ e r T d, ∀ fib ∈ support (SF (encoded (f:=f) p e)), ∀ H ∈ support (ST (encoded (f:=f) p e)),
      (a (e,fib) r H).fee T d ≤ directDebit (originalScenes (f:=f) p) Q (fun e => (v e).applyAt) h (fun e => (p e).t)
        e r T d fib H + other e r T d fib H) :
    (book p f v a).actual (outerLaw ξ p f) ≤ ((Q-2:ℕ):ℚ)*(1/2^272) + b := by
  refine ((book p f v a).no_increase (outerLaw ξ p f) (fun e r H => (a e r H).nn)).trans ?_
  rw [expected_fee]
  exact ready_rows ξ _ _ Q (fun e => (v e).applyAt) (budgetFees p f v a) h (fun e => (p e).t)
    (supply_eq p h) (fun i => (a i.1 i.2.1 i.2.2).nn) other b pos rest due
#print axioms raw_fit
#print axioms side_fit

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
