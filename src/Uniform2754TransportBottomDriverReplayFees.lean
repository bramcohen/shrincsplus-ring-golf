import Uniform2754TransportBottomDriverRecordFees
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
def rebuilt (f : CoreState) (n : ℕ) :=
  states (original (w.build a u))
    (c.responding frame (fun z => digestAt f z.1 z.2) (signedAt f)) pg n
theorem replay_fees (L : ℕ) (safe : pg.Safe L) (b : CoreState) (ok : TInv δ r T b)
    (source : install w a u draw (taped s g d) = c.responding frame T (opening δ r T)) :
    let f := c.ending δ r T (original (w.build a u)) pg [] (fun _ => false) n L b
    let reads := rebuilt w a u pg c f n
    (∑ i : Fin n, debit w a u draw s pg g d i.val) = (∑ i, feeAt w a u (reads i)) ∧
    survival w a u draw s pg g d n = flag (∀ i, ¬outputAt w a u g d i (reads i)) := by
  have eq := c.states_from_terminal δ r T (original (w.build a u)) pg n L safe b ok
  dsimp only at eq ⊢
  unfold rebuilt
  rw [eq,← source]
  constructor
  · exact Finset.sum_congr rfl (fun i _ => fee_eq w a u draw s pg g d i)
  · unfold survival
    apply congrArg flag
    apply propext
    constructor
    · intro h i
      exact mt (output_eq w a u draw s pg g d i).mpr (h i i.isLt)
    · intro h i _
      exact mt (output_eq w a u draw s pg g d i).mp (h i)
#print axioms replay_fees
end
end Uniform2754.Compiler.Tape
