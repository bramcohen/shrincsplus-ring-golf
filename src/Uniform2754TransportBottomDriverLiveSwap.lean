import Uniform2754TransportBottomDriverLiveWrapped
import Uniform2754TransportBottomDriverLiveResample
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A D : Type} {n : ℕ}

variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts frame opening)
open _root_.Alias29.TableRun
variable (c : Channel sz (K × Coord)) (δ : Dig) (r : Starts) (T : DigTab)

open Short2755.Primary.RootGame.Alias29.External.Projection (State)
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open OracleComp OracleComp.EvalDist Finset
open scoped ENNReal
abbrev Segment (i : Fin n) (sz : Sizes) (K : Type) := Fin (i.val+1) → Snapshot sz K
variable (L : ℕ) (init : State) (i : Fin n)
def liveAvg (F : Segment i sz K → Answer → ℝ≥0∞) :=
  avg (fair n) (fun t => expectedValue (startRun w a u draw pg g t c δ L init) fun y =>
    F (before w a u draw pg g t c i y.core) (t i))
theorem live_swap (safe : pg.Safe L) (F : Segment i sz K → Answer → ℝ≥0∞) :
    liveAvg w a u draw pg g c δ L init i F =
    liveAvg w a u draw pg g c δ L init i (fun p _ => avg singleDraw (F p)) := by
  unfold liveAvg
  rw [average_swap i]
  apply congrArg (avg (fair n))
  funext t
  rw [← avg_ev singleDraw (startRun w a u draw pg g t c δ L init) (fun z y => F (before w a u draw pg g t c i y.core) z)]
  apply congrArg (avg singleDraw)
  funext z
  simp only [Function.update_self]
  exact before_same w a u draw pg g t c δ L init safe i z (fun p => F p z)
#print axioms live_swap

def target (p : Segment i sz K) :=
  (p (Fin.last i.val)).bind (observation w a u g)
def struck (p : Segment i sz K) (z : Answer) :=
  ∃ q, target w a u g i p = some q ∧ protectedHit w a q z
def outLimit (p : Segment i sz K) :=
  if (target w a u g i p).isSome then ENNReal.ofReal (Menu.m : ℝ) else 0
theorem one_rate (W : ℝ≥0∞) (p : Segment i sz K) :
    avg singleDraw (fun z => W * ENNReal.ofReal (flag (struck w a u g i p z):ℝ)) ≤
      W * outLimit w a u g i p := by
  have h (f : Answer → ℝ≥0∞) : avg singleDraw (fun z => W * f z) = W * avg singleDraw f := by
    simp only [avg,mul_assoc,mul_sum]
  rw [h]
  apply mul_le_mul' le_rfl
  cases e : target w a u g i p with
  | none => simp [outLimit,struck,e,flag,avg_const]
  | some q =>
    simp only [struck,e,Option.some.injEq,exists_eq_left',outLimit,Option.isSome_some,if_true]
    exact average_flag w a q
theorem live_rate (safe : pg.Safe L) (W : Segment i sz K → ℝ≥0∞) :
    liveAvg w a u draw pg g c δ L init i
      (fun p z => W p * ENNReal.ofReal (flag (struck w a u g i p z):ℝ)) ≤
    liveAvg w a u draw pg g c δ L init i (fun p _ => W p * outLimit w a u g i p) := by
  rw [live_swap w a u draw pg g c δ L init i safe]
  apply avg_mono
  intro t
  apply expectedValue_mono
  intro y
  exact one_rate _ _ _ _ _ _ _
#print axioms live_rate
end
end Uniform2754.Compiler.Tape
