import Uniform2754TransportBottomDriverLivePrefix
import Uniform2754TransportBottomDriverMiddleReadout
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
open Channel.Live OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (run)
open scoped ENNReal
theorem wraps_agree (i : Fin n) (v : Answer) :
    Agrees (wrapped w a u draw g (Function.update d i v) c) (wrapped w a u draw g d c) i.val := by
  have eq (h : History sz) (lt : h.length < i.val) :
      routed w a u draw g (Function.update d i v) h = routed w a u draw g d h := by
    have hn := lt.trans i.isLt
    have ne : (⟨h.length,hn⟩ : Fin n) ≠ i := fun e => (Nat.ne_of_lt lt) (congrArg Fin.val e)
    funext q y z
    simp only [routed,dif_pos hn,Function.update_of_ne ne]
  exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun h hh => by simp only [wrapped,eq h hh],
    fun h hh => by simp only [wrapped,eq h hh]⟩

def startRun (L : ℕ) (s : State) :=
  run δ ((wrapped w a u draw g d c).project (original (w.build a u)) pg [] (fun _ => false)).player n L s

def before (i : Fin n) (f : CoreState) (k : Fin (i.val+1)) :=
  rebuilt w a u pg (wrapped w a u draw g d c) f n ⟨k.val,k.isLt.trans_le i.isLt⟩

theorem payment (L : ℕ) (s : State) (safe : pg.Safe L) (i : Fin n)
    (F : (Fin (i.val+1) → Snapshot sz K) → ℝ≥0∞) :
    expectedValue (startRun w a u draw pg g d c δ L s) (fun y => F (before w a u draw pg g d c i y.core)) =
      pay δ (wrapped w a u draw g d c) (original (w.build a u)) frame pg [] (fun _ => false)
        n L i.val s (fun l => F (fun k => l[k.val]?)) := by
  unfold startRun pay EV
  apply congrEV
  intro y _
  apply congrArg F
  funext k
  rw [public_prefix]
  exact states_eq _ _ pg (i.val+1) L safe k

theorem before_same (L : ℕ) (s : State) (safe : pg.Safe L) (i : Fin n) (v : Answer)
    (F : (Fin (i.val+1) → Snapshot sz K) → ℝ≥0∞) :
    let t := Function.update d i v
    expectedValue (startRun w a u draw pg g t c δ L s) (fun y => F (before w a u draw pg g t c i y.core)) =
      expectedValue (startRun w a u draw pg g d c δ L s) (fun y => F (before w a u draw pg g d c i y.core)) := by
  intro t
  rw [payment _ _ _ _ _ _ _ _ _ _ _ safe,payment _ _ _ _ _ _ _ _ _ _ _ safe]
  exact pay_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ (wraps_agree w a u draw g d c i v) i.isLt
    (by simp) safe
#print axioms before_same
end
end Uniform2754.Compiler.Tape
