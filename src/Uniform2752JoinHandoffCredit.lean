import Uniform2752JoinHistory

/-! Stop the lazy execution at the actual transfer to batch and
record the credit left at that point. A callback which returns to
seek has spent one slot and advanced the logical history once. -/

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

structure Handoff (l : Layer) (q : Hash) (T : Tree) (f : Tree.Prepare)
    (plan r : Plan) (s t : MachineState) (n credit : Nat) : Prop where
  pc : t.pc = Batch.fullPC l
  ctrl : t.getReg .x3 = 0xb2000
  saved : AllSaved r l q t T f
  mode : ModeZero l t
  data : RootData r l t
  env : Environment l t
  frame : Preserved s t
  child : r.child = plan.child
  label : r.label = plan.label
  off : cursorAt t 1 = 0
  spent : (prior r l (stepAt t 1)).length + slots t = credit
  price : n + JoinSweep.cost r.charge (LowerFrames.count l-2) + slots t =
    JoinSweep.cost plan.charge (LowerFrames.count l-2) + slots s

theorem JoinLoaded.until_counted (z : JoinLoaded plan l q s T f out) (pc : AtSeek s l 1)
    (hl : T.layer = Tip.JoinTip.layer l) (env : Environment l s) (p : Place) :
    ∃ t n, Run q s t n ∧
      ((End p l s t ∧ n ≤ JoinSweep.cost plan.charge (LowerFrames.count l-2) + slots s) ∨
        ∃ r, Handoff l q T f plan r s t n (out.length + slots s) ∧
          (0 < slots s → 0 < slots t)) := by
  generalize eq : slots s = fuel
  induction fuel using Nat.strong_induction_on generalizing plan s out with
  | h fuel ih =>
    obtain ⟨r,u,n,path,tr,exit⟩ := z.seek pc hl p
    have price := path.price
    have same := tr.slots_eq
    have state := tr.env env
    rcases exit with ⟨full,ctrl,data,off,history⟩ | ⟨stop,root,x,loaded⟩
    · have old := history.prior_eq off path.saved path.covered
      refine ⟨u,n,path.run,.inr ⟨r,⟨full,ctrl,path.saved,path.mode z.mode,data,state,
        tr.frame,path.child,path.label,off,?_,by omega⟩,by omega⟩⟩
      rw [← old,same,eq]
    obtain ⟨v,k,used,limited,result⟩ := act q state stop
    rcases result with done | ⟨again,one,lt⟩
    · exact ⟨v,_,path.run.trans used,.inl ⟨done.pre tr.frame,by omega⟩⟩
    obtain ⟨next,seek⟩ := loaded.retry again root
    obtain ⟨t,j,rest,last⟩ := ih (slots v) (by omega) next seek (again.env state) rfl
    have keep := tr.frame.trans (kept again.done)
    refine ⟨t,_,path.run.trans (used.trans rest),?_⟩
    rcases last with ⟨done,bound⟩ | ⟨a,back,positive⟩
    · exact .inl ⟨done.pre keep,by omega⟩
    have spent := back.spent
    rw [List.length_append,List.length_singleton] at spent
    have balance := back.price
    have live : 0 < slots v := Nat.pos_of_ne_zero (fun eq => again.more (BitVec.eq_of_toNat_eq eq))
    exact .inr ⟨a,⟨back.pc,back.ctrl,back.saved,back.mode,back.data,back.env,
      keep.trans back.frame,back.child.trans path.child,back.label.trans path.label,
      back.off,by omega,by omega⟩,fun _ => positive live⟩

theorem JoinLoaded.until_full (z : JoinLoaded plan l q s T f out) (pc : AtSeek s l 1)
    (hl : T.layer = Tip.JoinTip.layer l) (env : Environment l s) (p : Place) :
    ∃ t n, Run q s t n ∧
      ((End p l s t ∧ n ≤ JoinSweep.cost plan.charge (LowerFrames.count l-2) + slots s) ∨
        ∃ r, Handoff l q T f plan r s t n (out.length + slots s)) := by
  obtain ⟨t,n,path,done|⟨a,back,_⟩⟩ := z.until_counted pc hl env p
  · exact ⟨t,n,path,.inl done⟩
  · exact ⟨t,n,path,.inr ⟨a,back⟩⟩

#print axioms JoinLoaded.until_counted
#print axioms JoinLoaded.until_full
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
