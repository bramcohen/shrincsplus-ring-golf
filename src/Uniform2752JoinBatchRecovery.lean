import Uniform2752JoinBatchTurn
import Uniform2752JoinBatchExit

/-! The full recovery sweep reduces to the installed final loop on
one physical internal row with two published children. -/

namespace Alias29.U2752.JoinSweep.Physical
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


variable {l : Layer} {s t : MachineState} {j i n : Nat}

open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Focus AnyAdded)
open JoinPick (changes)

open Signer.Scan.Attached.Route.LowerCall.Physical (Graph Point bump)
open Signer.Scan.Attached.Route.LowerCall.Tip (blocks)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Same step_any)
open LowerFrames (seekPC)
open Signer.Scan.RingRows (Run)
open TopSeek (loc)

open Signer.Scan.Attached.Route.LowerCall (Again)
open JoinBand (Band)
open JoinLoop (Updated fieldNat)
variable {q : Hash} {u : MachineState} {m a p : Nat}

open Signer.Scan.Attached.Route.LowerCall.Batch (Listed Grid)
open Uniform2752.Digest (Place)
variable {init : MachineState} {xs ys : List Nat}

open JoinPick (Completed RawCursor)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (read_word)
open Uniform2752.JoinPartner (width)
variable {nx ny : Nat}

theorem recovery_of_finalize (last : Finalize q l) (p : Place) :
    Signer.Scan.Attached.Route.LowerCall.PhysicalRecovery q p l (Live l) := by
  refine recovery_of_internal ?_ p
  intro init z i lo inner s cur h
  have kids : 2*i+1 < count l := by omega
  have hi : i < count l := by omega
  obtain ⟨row,num⟩ := current_frame z cur lo hi
  obtain ⟨nx,xs,left⟩ := h.suffix (2*i) (by omega) (by omega)
  obtain ⟨ny,ys,right⟩ := h.suffix (2*i+1) (by omega) kids
  have active : Active l i init s nx ny :=
    ⟨lo,kids,⟨cur.frame,cur.root,cur.ports⟩,cur.mode (by omega),row,num.ge,h.graph,
      ⟨xs,left⟩,⟨ys,right⟩⟩
  have win := window_start z cur lo kids left.grows right.grows
  have pc := cur.pc
  rw [entry,if_neg (by omega)] at pc
  obtain ⟨t,k,path,bill,move,grow,size,links,r,out,pub⟩ := active.turn win pc last
  refine ⟨t,k,path,?_,move,h.push lo move (replace_row h.graph move hi grow size links) pub⟩
  rw [residual,if_neg (by omega)]
  omega

#print axioms recovery_of_finalize
end
end Alias29.U2752.JoinSweep.Physical
