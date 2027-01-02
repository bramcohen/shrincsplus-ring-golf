import Uniform2754TransportBottomDriverOuterMeterReduced
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
section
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

def billed (m : InputAt (E × FibTab) → Table → ℚ) :=
  (draws (fibLaw ξ dec) (freshScenes x)).ev (fun i => (counting Table).ev (m i))
theorem exact_billed (law : ∀ e, (x e).dist = decodeLaw (dec e))
    (m : InputAt (E × FibTab) → Table → ℚ) (nn : ∀ i T, 0 ≤ m i T) :
    ENNReal.ofReal (billed ξ dec x m : ℝ) =
      avg ξ (fun e => expectedValue (salts (x e)) fun r => avg (counting Table) fun T =>
        expectedValue (SF (dec e)) fun fib => expectedValue (ST (dec e)) fun H =>
          ENNReal.ofReal (m ((e,fib),r,H) T:ℝ)) := by
  rw [billed,←avg_nonneg _ _ (fun i => mean_nn _ _ (nn i)),draw_avg ξ dec x law]
  apply congrArg (avg ξ)
  funext e
  apply congrArg (expectedValue _)
  funext r
  rw [←Joint.Services.commute]
  simp only [avg_nonneg (counting Table) _ (nn _)]
#print axioms exact_billed

end Fresh
end

section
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

def rawAverage (f : E → Starts → Table → Rows → ℚ) :=
  avg ξ (fun e => expectedValue (salts (x e)) fun r => avg (counting Table) fun T =>
    ENNReal.ofReal (umean Rows (f e r T) : ℝ))
theorem charge_raw (law : ∀ e, (x e).dist = decodeLaw (dec e))
    (f : E → Starts → Table → Rows → ℚ) (nf : ∀ e r T g, 0 ≤ f e r T g)
    (m : InputAt (E × FibTab) → Table → ℚ) (nn : ∀ i T, 0 ≤ m i T)
    (cover : ∀ e r T, ∀ fib ∈ support (SF (dec e)), ∀ H ∈ support (ST (dec e)),
      f e r T (combined fib H) ≤ m ((e,fib),r,H) T) :
    rawAverage ξ x f ≤ ENNReal.ofReal (billed ξ dec x m:ℝ) := by
  rw [exact_billed ξ dec x law m nn]
  apply avg_mono
  intro e
  apply expectedValue_mono
  intro r
  apply avg_mono
  intro T
  rw [←raw_ev (dec e) (f e r T) (nf e r T)]
  simp only [joined,expectedValue_bind,expectedValue_pure]
  apply expectedValue_mono_of_support
  intro fib hf
  apply expectedValue_mono_of_support
  intro H hH
  exact ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (cover e r T fib hf H hH))
#print axioms charge_raw

variable (Q : ℕ)
local notation "Tick" => _root_.Uniform2754.Compiler.Tape (Q-2)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (feeMean)
theorem cap_billed (law : ∀ e, (x e).dist = decodeLaw (dec e))
    (a : InputAt (E × FibTab) → Table → Tick → ℚ)
    (nn : ∀ i U d, 0 ≤ a i U d) (cap : ℚ) (pos : 0 ≤ cap)
    (pc : ∀ e r T d, (expectedValue (SF (dec e)) fun fib => expectedValue (ST (dec e)) fun H =>
      ENNReal.ofReal (a ((e,fib),r,H) T d:ℝ)) ≤ ENNReal.ofReal (cap:ℝ)) :
    billed ξ dec x (fun i => feeMean Q (a i)) ≤ cap := by
  apply Rat.cast_le (K:=ℝ) |>.mp
  apply (ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr pos)).mp
  rw [exact_billed ξ dec x law (fun i => feeMean Q (a i)) (fun i T => mean_nn (fair (Q-2)) _ (nn i T))]
  refine le_trans (avg_mono ξ (b:=fun _ => ENNReal.ofReal (cap:ℝ)) ?_) (avg_const _ _).le
  intro e
  refine le_trans (expectedValue_mono _ (h:=fun _ => ENNReal.ofReal (cap:ℝ)) ?_) (expectedValue_const (by simp) _).le
  intro r
  refine le_trans (avg_mono _ (b:=fun _ => ENNReal.ofReal (cap:ℝ)) ?_) (avg_const _ _).le
  intro T
  simp only [feeMean,←avg_nonneg (fair (Q-2)) _ (nn _ _)]
  rw [Joint.Services.commute (fair (Q-2)) _ _ (fun d fib H =>
    ENNReal.ofReal (a ((e,fib),r,H) T d:ℝ))]
  exact le_trans (avg_mono _ (b:=fun _ => ENNReal.ofReal (cap:ℝ)) (pc e r T)) (avg_const _ _).le
#print axioms cap_billed

end Fresh
end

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

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family)
open _root_.Uniform2754.Compiler.Tape (fair)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer) (x : E → Scene)

theorem shadow (c b : Channel sz D) (u : D → _root_.Uniform2754.Menu.Label) (pg : Raw sz Bool)
    (g : c.grant = b.grant) (p : c.payload = b.payload)
    (o : ∀ q, frame q = none → ∀ es v, c.other es q v = b.other es q v)
    (fb : ∀ q s m, frame q = some (s,m) → ∀ es v y, c.fiber es q v y = b.fiber es q v y) :
    c.project u pg = b.project u pg := by
  induction pg with
  | done => rfl
  | ask q k ih =>
    rw [Channel.ask_project,Channel.ask_project]
    simp only [ih]
    funext es rel
    cases h : frame q with
    | none => simp only [Channel.hashBranch,o q h]
    | some z =>
      obtain ⟨s,m⟩ := z
      simp only [Channel.hashBranch,fb q s m h]
  | sign m k ih =>
    rw [Channel.sign_project,Channel.sign_project]
    funext es rel
    simp only [ih,Channel.signBranch,g,p]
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

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family)
open _root_.Uniform2754.Compiler.Tape (fair)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer) (x : E → Scene)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services
variable (z : Network) (Q : ℕ) (U : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2))
def connect (b : FibTab) : Network :=
  {z with fallback := {z.fallback with digest := fun es q y => takeAt (frame q) b y (z.fallback.digest es q y)}}
def linked (b : FibTab) := ((connect z b).machine (Q-2) U).driver U Q d
set_option maxRecDepth 1100
set_option backward.isDefEq.respectTransparency true


theorem proj_eq (c : Channel sz D) (u : D → _root_.Uniform2754.Menu.Label) (pg : Raw sz Bool) :
    c.proj u frame pg = c.project u pg := by
  unfold Channel.proj Channel.project
  rfl
end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
