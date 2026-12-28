import Uniform2752JoinPosition
import Uniform2752JoinRows

/-! Compare the three logical tree shapes with the actual frame
schedule. Only the root has an offer count instead of a list capacity. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

variable {l : Layer} {s : MachineState} {j : Nat}
open Uniform2752.Trees (Shape)
open Uniform2752.JoinRows (layout)

def scheduled (l : Layer) (j : Nat) : Shape → Bool
  | .leaf n => decide (count l/2 ≤ j ∧ n = capacity l j)
  | .join m _ c x y => decide (j < count l/2 ∧ m = modulus l j ∧
      (j = 1 ∨ c = capacity l j)) && scheduled l (2*j) x && scheduled l (2*j+1) y

set_option maxHeartbeats 8000000 in
theorem installed_schedule (l : Layer) : scheduled l 1 (Uniform2752.JoinRows.layout (layer l)) = true := by
  cases l <;> decide +kernel

theorem installed_fits (l : Layer) : fits (layer l) 1 (Uniform2752.JoinRows.layout (layer l)) = true := by
  cases l
  · exact Uniform2752.JoinHeap.lower 0
  · exact Uniform2752.JoinHeap.lower 1
  · exact Uniform2752.JoinHeap.lower 2

def atShape (l : Layer) (i : Nat) : Shape :=
  if i < 2 then Uniform2752.JoinRows.layout (layer l) else
    match atShape l (i/2) with
    | .leaf n => .leaf n
    | .join _ _ _ x y => if i%2 = 0 then x else y
termination_by i
decreasing_by omega

theorem at_children {x y : Shape} {m n c : Nat} (lo : 1 ≤ j)
    (h : atShape l j = .join m n c x y) :
    atShape l (2*j) = x ∧ atShape l (2*j+1) = y := by
  constructor
  · rw [atShape,if_neg (by omega),show 2*j/2 = j by omega,h]
    exact if_pos (by omega)
  · rw [atShape,if_neg (by omega),show (2*j+1)/2 = j by omega,h]
    exact if_neg (by omega)

#print axioms installed_schedule
#print axioms installed_fits
#print axioms at_children
end
end Alias29.U2752.JoinSweep
