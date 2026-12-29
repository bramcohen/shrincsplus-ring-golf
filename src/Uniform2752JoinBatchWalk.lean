import Uniform2752JoinBatchFinish
import Uniform2752JoinBatchInsert

/-! Run the installed comparison loop with the link invariant.
The count of new slots increases on insertion, including a twin. -/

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

theorem walk_chain (q : Hash) (site : OwnerMatched.Site b r) (pc : s.pc = loc b (r+85))
    (h : Bounds g p m) (v : HT3.Loop.Live g p m n s ps x y)
    (wire : Wired l i orig s g) (chain : Chain l i orig s g n ps) (le : turns g x y ≤ fuel) :
    Walked q l i orig b r g p m n fuel s ps := by
  induction fuel generalizing s ps n x y with
  | zero =>
    have := v.cur.col
    unfold turns at le
    omega
  | succ fuel ih =>
    obtain ⟨u,ys,k,path,limit,action,regs,frame,out⟩ := OwnerLoop.precise site pc h v
    have moved := chain.turn h.aligned.2 frame
    have next := wire.move (JoinAction.later_of_frame frame)
    have cont : Walked q l i orig b r g p m n fuel u ys := by
      cases out with
      | last _ _ here ready fields => exact moved.finish site here ready fields h q fuel
      | reset stop more here live =>
        have := TopBatch.Next.next_row stop more
        exact ih here live next moved (by omega)
      | skip lt _ here live =>
        have := TopBatch.Next.next_col (i := x) lt
        exact ih here live next moved (by omega)
      | @reuse w z lt query old _ exit =>
        have added := moved.reuse old w
        have := TopBatch.Next.next_col (i := x) lt
        rcases exit with ⟨here,live⟩ | ⟨here,ready,fields,_⟩
        · exact ih here live next added (by omega)
        · exact added.finish site here ready fields h q fuel
      | issue lt query _ here pair live left right _ =>
        have := TopBatch.Next.next_col (i := x) lt
        obtain ⟨lhs,rhs⟩ := wire.pair v.cur.row lt (left.trans query.left) (right.trans query.right)
        obtain ⟨z,scan,upper,run,saved,keep,exit⟩ := OwnerLoop.insert q site here pair h live
        have added := moved.insert next h live saved lhs rhs
        have after : Walked q l i orig b r g p m (n+1) fuel z (refresh z ps (g.a+32*n)) := by
          rcases exit with ⟨again,cur⟩ | ⟨done,ready,fields,_⟩
          · exact ih again cur (next.move (JoinAction.later_of_keep h keep.frame)) added (by omega)
          · exact added.finish site done ready fields h q fuel
        obtain ⟨t,zs,blocks,_,rest,final⟩ := after
        exact ⟨t,zs,_,_,.insert here live pair run saved keep upper rest,
          by rw [show n+(blocks+1) = n+1+blocks by omega];exact final⟩
    obtain ⟨t,zs,_,_,rest,final⟩ := cont
    exact ⟨t,zs,_,_,.turn pc v path action limit regs (OwnerLoop.keep h frame) rest,final⟩

#print axioms walk_chain
end
end Alias29.U2752.JoinSweep.Physical
