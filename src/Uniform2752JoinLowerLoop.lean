import Uniform2752JoinLazySearch

/-! Execute lower seek through the caller's return. Producer HASH
blocks debit the remaining completion cost. Each callback retry
consumes a slot and preserves the producer balances. -/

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

theorem JoinLoaded.run (z : JoinLoaded plan l q s T f out) (pc : AtSeek s l 1)
    (hl : T.layer = Tip.JoinTip.layer l) (env : Environment l s) (p : Place) :
    ∃ t n, Run q s t n ∧ n ≤ JoinSweep.cost plan.charge (LowerFrames.count l-2) + slots s ∧
      End p l s t := by
  generalize eq : slots s = fuel
  induction fuel using Nat.strong_induction_on generalizing plan s out with
  | h fuel ih =>
    obtain ⟨r,u,n,path,tr,exit⟩ := z.seek pc hl p
    have price := path.price
    have same := tr.slots_eq
    have state := tr.env env
    rcases exit with ⟨full,ctrl,data,_,_⟩ | ⟨stop,root,x,loaded⟩
    · have mode := path.mode z.mode
      obtain ⟨t,k,rest,bound,done⟩ := Batch.clean_pass (plan := r) (q := q) (f := f) hl
        (fun i lo hi => (path.saved i lo hi).state) full mode.mode mode.clean mode.last
        mode.root mode.ports ctrl data.kids state p
      exact ⟨t,_,path.run.trans rest,by omega,done.pre tr.frame⟩
    obtain ⟨v,k,used,limited,result⟩ := act q state stop
    rcases result with done | ⟨again,one,lt⟩
    · exact ⟨v,_,path.run.trans used,by omega,done.pre tr.frame⟩
    obtain ⟨next,seek⟩ := loaded.retry again root
    obtain ⟨t,j,rest,bound,done⟩ := ih (slots v) (by omega) next seek (again.env state) rfl
    exact ⟨t,_,path.run.trans (used.trans rest),by omega,
      done.pre (tr.frame.trans (kept again.done))⟩

#print axioms JoinLoaded.run
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
