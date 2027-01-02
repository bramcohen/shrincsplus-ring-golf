import Uniform2754TransportBottomDriverOuterSliceApply
import Uniform2754TransportBottomDriverOuterFib
import Uniform2754TransportBottomDriverOuterEffective
import Uniform2754TransportBottomDriverOuterSliceAssembly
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
section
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
def feeValue (e : E) (r : Starts) (fib : FibTab) (H : DigTab) (T : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2)) :=
  _root_.Uniform2754.Compiler.Tape.weighted (fun y => (a y).fee)
    (select (Joint.tablesOf (freshScenes x) Q a) ((e,fib),r,H) T) d

theorem slice_eq (law : ∀ e, (x e).dist = decodeLaw (dec e))
    (nn : ∀ y T d, 0 ≤ (a y).fee T d)
    (ν : E → Law Table)
    (agree : ∀ y, Joint.slice ((Joint.tablesOf (freshScenes x) Q a y).cfg.good) = ν y.1.1) :
    ENNReal.ofReal (Joint.residualMean (fibLaw ξ dec) (freshScenes x) Q a:ℝ) =
      avg ξ fun e => expectedValue (salts (x e)) fun r =>
        expectedValue (SF (dec e)) fun fib => expectedValue (ST (dec e)) fun H =>
          avg (ν e) fun T => avg (fair (Q-2)) (fun t => feeValue x Q a e r fib H T t) := by
  have mass : ∀ i, (Joint.tablesOf (freshScenes x) Q a i).mass = (Joint.tablesOf (freshScenes x) Q a i).cfg.good.card := by intro i; simp only [Joint.tablesOf]
  unfold Joint.residualMean
  rw [Joint.mean_avg _ _ mass _ nn,draw_avg ξ dec x law]
  simp only [agree,feeValue]
end

section
section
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
set_option maxRecDepth 3200
theorem slice_bound (law : ∀ e, (x e).dist = decodeLaw (dec e))
    (ν : E → Law Table) (agree : ∀ y, Joint.slice ((Joint.tablesOf (freshScenes x) Q a y).cfg.good) = ν y.1.1)
    (nn : ∀ y T d, 0 ≤ (a y).fee T d)
    (cap : ℚ) (pos : 0 ≤ cap)
    (pc : ∀ e r T d, (expectedValue (SF (dec e)) fun fib => expectedValue (ST (dec e)) fun H =>
      ENNReal.ofReal ((a ((e,fib),r,H)).fee T d:ℝ)) ≤ ENNReal.ofReal (cap:ℝ)) :
    Joint.residualMean (fibLaw ξ dec) (freshScenes x) Q a ≤ cap := by
  suffices h : ENNReal.ofReal (Joint.residualMean (fibLaw ξ dec) (freshScenes x) Q a:ℝ) ≤ ENNReal.ofReal (cap:ℝ) from
    Rat.cast_le.mp ((ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr pos)).mp h)
  rw [slice_eq ξ dec x Q a law nn ν agree]
  refine le_trans (avg_mono ξ (b:=fun _ => ENNReal.ofReal (cap:ℝ)) ?_) (avg_const _ _).le
  intro e
  refine le_trans (expectedValue_mono _ (h:=fun _ => ENNReal.ofReal (cap:ℝ)) ?_) (expectedValue_const (by simp) _).le
  intro r
  rw [commute (ν e) _ _ (fun T fib H =>
    avg (fair (Q-2)) (fun t => feeValue x Q a e r fib H T t))]
  refine le_trans (avg_mono _ (b:=fun _ => ENNReal.ofReal (cap:ℝ)) ?_) (avg_const _ _).le
  intro T
  rw [commute (fair (Q-2)) _ _ (fun d fib H => feeValue x Q a e r fib H T d)]
  refine le_trans (avg_mono _ (b:=fun _ => ENNReal.ofReal (cap:ℝ)) ?_) (avg_const _ _).le
  intro d
  refine le_trans ?_ (pc e r T d)
  apply expectedValue_mono
  intro fib
  apply expectedValue_mono
  intro H
  unfold feeValue select
  split
  · exact le_rfl
  exact bot_le
end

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
set_option maxRecDepth 3200
theorem slice_rows (same_good : ∀ y, (Joint.tablesOf (freshScenes x) Q a y).cfg.good = (x y.1.1).z.good) (law : ∀ e, (x e).dist = decodeLaw (dec e))
    (nn : ∀ y T d, 0 ≤ (a y).fee T d)
    (other : E → Starts → Table → _root_.Uniform2754.Compiler.Tape (Q-2) → FibTab → DigTab → ℚ)
    (b : ℚ) (pos : 0 ≤ b)
    (rest : ∀ e r T d, (expectedValue (SF (dec e)) fun fib => expectedValue (ST (dec e)) fun H =>
      ENNReal.ofReal (other e r T d fib H : ℝ)) ≤ ENNReal.ofReal (b:ℝ))
    (due : ∀ e r T d, ∀ fib ∈ support (SF (dec e)), ∀ H ∈ support (ST (dec e)),
      (a ((e,fib),r,H)).fee T d ≤ retryBill x Q h t e r T d fib H + other e r T d fib H) :
    Joint.residualMean (fibLaw ξ dec) (freshScenes x) Q a ≤ ((Q-2:ℕ):ℚ)*(1/2^272) + b := by
  apply slice_bound ξ dec x Q a law (fun e => Joint.slice (x e).z.good) (fun y => congrArg Joint.slice (same_good y)) nn _ (by positivity)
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
end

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
set_option maxRecDepth 3200
open Physical

variable (p : E → Basis) {f : Failures} (h : usable f)
theorem slice_effective (supplied : ∀ y, PhysicalData (freshScenes (originalScenes (f:=f) p)) Q y)
    (good : ∀ y, (Joint.tablesOf (freshScenes (originalScenes (f:=f) p)) Q supplied y).cfg.good =
      (originalScenes (f:=f) p y.1.1).z.good)
    (nn : ∀ y T d, 0 ≤ (supplied y).fee T d)
    (other : E → Starts → Table → _root_.Uniform2754.Compiler.Tape (Q-2) → FibTab → DigTab → ℚ)
    (b : ℚ) (pos : 0 ≤ b)
    (rest : ∀ e r T d, (expectedValue (SF ((encoded (f:=f) p) e)) fun fib => expectedValue (ST ((encoded (f:=f) p) e)) fun H =>
      ENNReal.ofReal (other e r T d fib H : ℝ)) ≤ ENNReal.ofReal (b:ℝ))
    (due : ∀ e r T d, ∀ fib ∈ support (SF ((encoded (f:=f) p) e)), ∀ H ∈ support (ST ((encoded (f:=f) p) e)),
      (supplied ((e,fib),r,H)).fee T d ≤ retryBill (originalScenes (f:=f) p) Q h (fun e => (p e).t) e r T d fib H + other e r T d fib H) :
    Joint.residualMean (fibLaw ξ (encoded (f:=f) p)) (freshScenes (originalScenes (f:=f) p)) Q supplied ≤ ((Q-2:ℕ):ℚ)*(1/2^272) + b := by
  exact slice_rows ξ (encoded (f:=f) p) (originalScenes (f:=f) p) Q supplied h (fun e => (p e).t) good (supply_eq p h) nn other b pos rest due
end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
