import Uniform2752JoinBatchChain
import Uniform2752JoinTurn
import OwnerLoopFull2752

/-! The final filter writes only to USED and to the pointer buffer.
It leaves the record links intact. -/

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
open TopBatch.Next (Layout)
variable {g : TopBatch.Next.Layout}
open Signer.Scan.Lower (children)
open TopBatch (Items)
open TopSeek (loc)
open HT3.Loop (Bounds refresh)
variable {orig : MachineState} {ps ts : Items} {b : Word} {r x y k : Nat}
open OwnerLoop (History)
open TopBatch.Next (Ready turns)
open OwnerMatched (Site)
variable {fuel blocks' cycles : Nat}

def Walked (q : Hash) (l : Layer) (i : Nat) (orig : MachineState)
    (b : Word) (r : Nat) (g : TopBatch.Next.Layout) (p m n fuel : Nat)
    (s : MachineState) (ps : Items) :=
  ∃ t ys blocks cycles, History q b r g p m n fuel s ps t ys blocks cycles ∧
    Chain l i orig t g (n+blocks) ys

theorem Chain.finish (h : Chain l i orig s g n ps) (site : OwnerMatched.Site b r)
    (pc : s.pc = loc b (r+127)) (ready : Ready g s ps) (fields : HT3.Loop.Fields g p m n s)
    (bounds : Bounds g p m) (q : Hash) (fuel : Nat) :
    Walked q l i orig b r g p m n fuel s ps := by
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  have := ready.size
  obtain ⟨t,run,done⟩ := OwnerBatch.filter_run site pc ready.ctl.ne ready.ctl.frame
    g.frame.1 g.frame.2.1 (by omega) ready.data.out g.array.1 ready.output.listed ready.used
    (by omega)
  refine ⟨t,ps,_,_,.finish pc ready fields run done,h.move bounds.aligned.2 ?_⟩
  intro z lo hi ok
  exact done.words z ok (by omega) (.inl (by omega))

#print axioms Chain.finish
end
end Alias29.U2752.JoinSweep.Physical
