import Uniform2754TransportBottomDriverOuterPhysicalDispatch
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
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Network feeMean)
variable (Q : ℕ) (v : E → Table → Network) (a : InputAt (E × FibTab) → Table → _root_.Uniform2754.Compiler.Tape (Q-2) → ℚ)
variable {f : Failures} (h : usable f) (t : E → Carry)
def directDebit (e : E) (r : Starts) (T : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2))
    (fib : FibTab) (H : DigTab) :=
  debit (config (x e).game) r (Q-2) h (t e) (direct (v e T) Q T d (sampled (v e T))) fib H
theorem ready_rows (law : ∀ e, (x e).dist = decodeLaw (dec e))
    (nn : ∀ y T d, 0 ≤ a y T d)
    (other : E → Starts → Table → _root_.Uniform2754.Compiler.Tape (Q-2) → FibTab → DigTab → ℚ)
    (b : ℚ) (pos : 0 ≤ b)
    (rest : ∀ e r T d, (expectedValue (SF (dec e)) fun fib => expectedValue (ST (dec e)) fun H =>
      ENNReal.ofReal (other e r T d fib H : ℝ)) ≤ ENNReal.ofReal (b:ℝ))
    (due : ∀ e r T d, ∀ fib ∈ support (SF (dec e)), ∀ H ∈ support (ST (dec e)),
      a ((e,fib),r,H) T d ≤ directDebit x Q v h t e r T d fib H + other e r T d fib H) :
    billed ξ dec x (fun i => feeMean Q (a i)) ≤ ((Q-2:ℕ):ℚ)*(1/2^272) + b := by
  apply cap_billed ξ dec x Q law a nn _ (by positivity)
  intro e r T d
  have paid := player_price (direct (v e T) Q T d (sampled (v e T))) (Q-2) (dec e) (config (x e).game) r h (t e) (public_sample (v e T) Q T d)
  rw [Rat.cast_add,ENNReal.ofReal_add (Rat.cast_nonneg.mpr (by positivity)) (Rat.cast_nonneg.mpr pos)]
  refine le_trans ?_ (add_le_add paid (rest e r T d))
  rw [←expectedValue_add]
  apply expectedValue_mono_of_support
  intro fib hf
  rw [←expectedValue_add]
  apply expectedValue_mono_of_support
  intro H hH
  have eq := Rat.cast_le (K:=ℝ) |>.mpr (due e r T d fib hf H hH)
  rw [Rat.cast_add] at eq
  exact (ENNReal.ofReal_le_ofReal eq).trans ENNReal.ofReal_add_le
#print axioms ready_rows

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
