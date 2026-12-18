import Uniform2754TransportBottomDriverRegion
import Uniform2754TransportBottomDriverRecoveredStates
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
abbrev Snapshot (sz : Sizes) (K : Type) := Option (RunState sz (K × Coord))
def feeAt : Snapshot sz K → ℚ
  | none => 0
  | some z => if (w.firstOperand (w.build a u).excluded z.2 (request z.1)).isSome
      then Menu.Transport.Probe.ceiling else 0

def outputAt (i : Fin n) : Snapshot sz K → Prop
  | none => False
  | some z => ∃ q, observation w a u g z = some q ∧ protectedHit w a q (d i)

theorem fee_eq (i : Fin n) :
    debit w a u draw s pg g d i.val =
      feeAt w a u (observe (walk w a u draw s pg g d i.val)) := by
  unfold debit Action.rent Menu.Transport.Probe.rent
  have he : Action.live w (w.build a u).excluded (action w a u draw s pg g d i.val)
      (original (w.build a u)) ↔ (w.firstOperand (w.build a u).excluded (walk w a u draw s pg g d i.val).2
      (request (walk w a u draw s pg g d i.val).1)).isSome := Iff.rfl
  rw [if_congr he rfl rfl]
  generalize walk w a u draw s pg g d i.val = z
  rcases z with ⟨⟨t,es⟩,r⟩
  cases t with
  | done b => exact if_neg (silent w _ r)
  | ask | sign => rfl

theorem output_eq (i : Fin n) :
    strike w a u draw s pg g d i ↔
      outputAt w a u g d i (observe (walk w a u draw s pg g d i.val)) := by
  unfold strike
  generalize walk w a u draw s pg g d i.val = z
  rcases z with ⟨⟨t,es⟩,r⟩
  cases t with
  | done b => simp [observation,observe,outputAt]
  | ask | sign => rfl
#print axioms fee_eq
#print axioms output_eq
end
end Uniform2754.Compiler.Tape
