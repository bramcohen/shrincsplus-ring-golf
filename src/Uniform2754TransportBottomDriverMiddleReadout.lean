import Uniform2754TransportBottomDriverWrapped
import Uniform2754TransportBottomDriverVisible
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
open Short2755.Primary.RootGame.Alias29.External.Stopped
open scoped ENNReal
def middleReward : Reader.Reward Message _root_.Alias29.Digest.Answer where
  hit f := ∃ i, outputAt w a u g d i (rebuilt w a u pg (wrapped w a u draw g d c) f n i)
  fee f := ENNReal.ofReal ((∑ i : Fin n,
    feeAt w a u (rebuilt w a u pg (wrapped w a u draw g d c) f n i)) : ℚ)

theorem middle_eq (L : ℕ) (safe : pg.Safe L) (b : CoreState) (ok : TInv δ r T b) :
    let f := (wrapped w a u draw g d c).ending δ r T (original (w.build a u)) pg [] (fun _ => false) n L b
    let z := { f with otherBad := false }
    let R := middleReward w a u draw pg g d c
    let svc := c.responding frame T (opening δ r T)
    (R.hit z ↔ ∃ i, strike w a u draw svc pg g d i) ∧
    R.fee z = ENNReal.ofReal ((∑ i : Fin n, debit w a u draw svc pg g d i.val) : ℚ) := by
  let f := (wrapped w a u draw g d c).ending δ r T (original (w.build a u)) pg [] (fun _ => false) n L b
  let svc := c.responding frame T (opening δ r T)
  have h := replay_fees w a u draw svc pg g d (wrapped w a u draw g d c) δ r T L safe b ok
    (source_wrapped w a u draw g d c δ r T frame)
  let reads := rebuilt w a u pg (wrapped w a u draw g d c) f n
  have eq : survival w a u draw svc pg g d n = flag (∀ i, ¬outputAt w a u g d i (reads i)) := h.2
  constructor
  · change (∃ i, outputAt w a u g d i (reads i)) ↔ ∃ i, strike w a u draw svc pg g d i
    have he : (∀ i, ¬strike w a u draw svc pg g d i) ↔ (∀ i, ¬outputAt w a u g d i (reads i)) := by
      unfold survival flag at eq
      simp only [show ∀ i : Fin n, i.val < n from fun i => i.isLt, true_implies] at eq
      split at eq <;> split at eq <;> simp_all only [iff_self,not_false_eq_true,one_ne_zero,zero_ne_one]
    simpa only [not_forall,not_not] using he.not.symm
  · exact congrArg (fun y : ℚ => ENNReal.ofReal y) h.1.symm
#print axioms middle_eq
end
end Uniform2754.Compiler.Tape
