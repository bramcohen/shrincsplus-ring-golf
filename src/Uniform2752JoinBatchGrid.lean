import Uniform2752JoinReserveLoop
import Uniform2752JoinBatchRows
import Uniform2752JoinTwinExit

/-! At recovery entry the processed suffix is empty. At exit, its
two remaining lists and the graph give the root combine invariant. -/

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

theorem Finished.restart (z : Live l s) (back : OwnerBatch.Restarted (seekPC l) s t) :
    Finished l s (count l-1) t := by
  refine ⟨(z.state.quiet back.mem).graph,?_⟩
  intro j lo hi
  omega

theorem Finished.grid (z : Live l init) (cur : Cursor l init 1 t) (h : Finished l init 1 t)
    (p : Place) : Grid p l t := by
  have hi : 3 < count l := by cases l <;> decide
  obtain ⟨n,ls,left⟩ := h.suffix 2 (by decide) (by omega)
  obtain ⟨m,rs,right⟩ := h.suffix 3 (by decide) hi
  have root : read t (base 1+16) = base 2 :=
    (cur.frames _ (by decide) (by decide) (by constructor <;> decide)).trans z.kids
  refine h.graph.grid p ?_ (left.listed (by decide) (by omega) h.graph)
    (right.listed (by decide) hi h.graph) ?_ ?_ ?_ ?_ left.ptr right.ptr
  · exact (TopBatch.word_read t (base 1+16)).trans (congrArg w root)
  · exact (TopBatch.word_read t (base 2+48)).trans (congrArg w left.lower)
  · exact (TopBatch.word_read t (base 2+52)).trans (congrArg w left.upper)
  · exact (TopBatch.word_read t (base 3+48)).trans (congrArg w right.lower)
  · exact (TopBatch.word_read t (base 3+52)).trans (congrArg w right.upper)

open Signer.Scan.Attached.Route.LowerCall (PhysicalRecovery)
open Signer.Scan.Attached.Route.LowerCall.Batch (LocalRecovery marked_full)

theorem recovery_of_local
    (work : ∀ s, Live l s → LocalRecovery q l s (Finished l s)) (p : Place) :
    PhysicalRecovery q p l (Live l) := by
  intro s z pc env
  by_cases clean : s.getReg .x26 = 0
  · exact (work s z).launch pc z.mode.mode clean z.mode.last z.mode.root z.mode.ports
      z.ctrl env (fun _ back => .restart z back) (fun _ cur h => h.grid z cur p)
  obtain ⟨t,run,exit,_⟩ := marked_full pc z.ctrl ⟨z.mode.mode,clean⟩ env q p
  exact ⟨t,0,run,Nat.zero_le _,exit⟩

#print axioms recovery_of_local
end
end Alias29.U2752.JoinSweep.Physical
