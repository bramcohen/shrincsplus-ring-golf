import Uniform2754TransportBottomDriverOuterActivePack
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
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer)
    (x : E → Scene) (Q : ℕ) (a : ∀ y, PhysicalData (freshScenes x) Q y)

variable {f : Failures} (h : usable f) (t : E → Carry)
def triedAt (e : E) (T : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2)) (fib : FibTab) :=
  statePlayer ((x e).pack (Q-2) T (2^40) tightO (.inl rfl)) (T ∈ (x e).z.good) d fib
def retryBill (e : E) (r : Starts) (T : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2))
    (fib : FibTab) (H : DigTab) :=
  debit (config (x e).game) r (Q-2) h (t e) (triedAt x Q e T d) fib H
theorem charged_rows (law : ∀ e, (x e).dist = decodeLaw (dec e))
    (nn : ∀ y T d, 0 ≤ (a y).fee T d)
    (other : E → Starts → Table → _root_.Uniform2754.Compiler.Tape (Q-2) → FibTab → DigTab → ℚ)
    (b : ℚ) (pos : 0 ≤ b)
    (rest : ∀ e r T d, (expectedValue (SF (dec e)) fun fib => expectedValue (ST (dec e)) fun H =>
      ENNReal.ofReal (other e r T d fib H : ℝ)) ≤ ENNReal.ofReal (b:ℝ))
    (due : ∀ e r T d, ∀ fib ∈ support (SF (dec e)), ∀ H ∈ support (ST (dec e)),
      (a ((e,fib),r,H)).fee T d ≤ retryBill x Q h t e r T d fib H + other e r T d fib H) :
    residualMean (fibLaw ξ dec) (freshScenes x) Q a ≤ ((Q-2:ℕ):ℚ)*(1/2^272) + b := by
  apply residual_bound ξ dec x Q a law nn _ (by positivity)
  intro e r T d
  have paid := player_price (triedAt x Q e T d) (Q-2) (dec e) (config (x e).game) r h (t e) (priced ((x e).pack (Q-2) T (2^40) tightO (.inl rfl)) (T ∈ (x e).z.good) d)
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
#print axioms charged_rows

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
