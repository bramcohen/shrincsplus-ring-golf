import Uniform2752JoinHandoffCredit
import Uniform2752JoinActOne

/-! Exact accounting at the last lazy offer or the transfer to recovery.
Each entry in Retries is a real callback that returned to search. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer (Tree)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.Digest (Place)
open TopBatch (w read)
open JoinSweep (Plan Travel ModeZero AllSaved Covered RootData Offers AtSeek Issued cost)
open LowerFrames (seekPC base)
open RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

variable {s t u : MachineState} {l : Layer} {plan r : Plan} {out : List Pair}
  {q : Hash} {T : Tree} {f : Tree.Prepare} {n : Nat}
open JoinSweep (cursorAt stepAt prior)

variable {start : MachineState} {init : Plan} {p : Place}

inductive Retries (l : Layer) (q : Hash) (T : Tree) (f : Tree.Prepare)
    (init : Plan) (start : MachineState) : Plan → MachineState → List Pair → Prop where
  | nil : Retries l q T f init start init start []
  | more {plan r : Plan} {s u v : MachineState} {xs : List Pair} {x : Pair} {n : Nat}
      (prev : Retries l q T f init start plan s xs)
      (path : Travel l q T f 1 plan r s u n)
      (offer : JoinLoaded r l q u T f (xs ++ [x]))
      (call : Run q u v 1) (retry : Again q l u v) :
      Retries l q T f init start r v (xs ++ [x])

def remaining (l : Layer) (plan : Plan) := JoinSweep.cost plan.charge (LowerFrames.count l-2)

structure Meter (l : Layer) (q : Hash) (T : Tree) (f : Tree.Prepare)
    (init : Plan) (start : MachineState) (plan : Plan) (s : MachineState)
    (out : List Pair) (n : Nat) : Prop where
  retries : Retries l q T f init start plan s out
  run : Run q start s n
  frame : Preserved start s
  child : plan.child = init.child
  label : plan.label = init.label
  live : 0 < slots s
  credit : out.length + slots s = slots start
  balance : n + remaining l plan = remaining l init + out.length

structure LastOffer (l : Layer) (q : Hash) (T : Tree) (f : Tree.Prepare)
    (init : Plan) (start t : MachineState) (n : Nat) (p : Place) : Prop where
  done : End p l start t
  exactPrice : ∃ plan s xs i r u x m,
    Meter l q T f init start plan s xs i ∧ Travel l q T f 1 plan r s u m ∧
    JoinLoaded r l q u T f (xs ++ [x]) ∧ u.pc = (parent l).base ∧
    Run q u t 1 ∧ n = i + m + 1 ∧ n + remaining l r = remaining l init + (xs.length + 1)

theorem Meter.finish (meter : Meter l q T f init start plan s out n)
    (z : JoinLoaded plan l q s T f out) (pc : AtSeek s l 1)
    (hl : T.layer = Tip.JoinTip.layer l) (env : Environment l s) (p : Place) :
    ∃ t k, Run q start t k ∧
      (LastOffer l q T f init start t k p ∨
        ∃ r, Handoff l q T f init r start t k (slots start) ∧ 0 < slots t ∧
          ∃ plan s xs i m, Meter l q T f init start plan s xs i ∧
            Travel l q T f 1 plan r s t m ∧ k = i + m ∧ xs = prior r l (stepAt t 1)) := by
  generalize eq : slots s = fuel
  induction fuel using Nat.strong_induction_on generalizing plan s out n with
  | h fuel ih =>
    obtain ⟨r,u,m,path,tr,exit⟩ := z.seek_offer pc hl p
    have price : m + remaining l r = remaining l plan := path.price
    have same := tr.slots_eq
    have state := tr.env env
    have credit := meter.credit
    have balance := meter.balance
    have live := meter.live
    have sofar := meter.run.trans path.run
    have keep := meter.frame.trans tr.frame
    rcases exit with ⟨full,ctrl,data,off,history⟩ | ⟨stop,here,root,x,loaded⟩
    · have old := history.prior_eq off path.saved path.covered
      refine ⟨u,n+m,sofar,.inr ⟨r,⟨full,ctrl,path.saved,path.mode z.mode,data,state,
        keep,path.child.trans meter.child,path.label.trans meter.label,off,?_,?_⟩,
        by omega,plan,s,out,n,m,meter,path,rfl,old⟩⟩
      · rw [← old,same,credit]
      · unfold remaining at balance price
        omega
    obtain ⟨v,used,result⟩ := act_one q state stop here (by omega)
    rcases result with done | ⟨again,lt⟩
    · exact ⟨v,_,sofar.trans used,.inl ⟨done.pre keep,plan,s,out,n,r,u,x,m,
        meter,path,loaded,here,used,rfl,by omega⟩⟩
    obtain ⟨next,seek⟩ := loaded.retry again root
    have step : Meter l q T f init start r v (out ++ [x]) (n+m+1) := by
      refine ⟨.more meter.retries path loaded used again,sofar.trans used,
        keep.trans (kept again.done),path.child.trans meter.child,path.label.trans meter.label,
        Nat.pos_of_ne_zero (fun e => again.more (BitVec.eq_of_toNat_eq e)),?_,?_⟩ <;>
        rw [List.length_append,List.length_singleton] <;> omega
    exact ih (slots v) (by omega) step next seek (again.env state) rfl

#print axioms Meter.finish
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
