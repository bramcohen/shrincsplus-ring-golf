import Uniform2752JoinReserve

/-! Budget composition for physical lazy search. A transfer to
recovery spends only the residual allowance. Each retry consumes a
slot but leaves the producer allowance unchanged. -/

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


open JoinSweep.Physical (reserve reserve_retry)
variable {I J : MachineState → Prop} {p : Place}

def PhysicalSeek (q : Hash) (p : Place) (l : Layer) (I J : MachineState → Prop) :=
  ∀ s, I s → AtSeek s l 1 → Environment l s →
    ∃ t k, Run q s t k ∧ k + reserve l t ≤ reserve l s ∧ Transfer s t ∧
      ((t.pc = Batch.fullPC l ∧ J t) ∨
       (Stop p l t ∧ t.getMem 0xb2008 = t.getMem 0x2008 ∧
        ∀ u, Again q l t u → I u ∧ AtSeek u l 1))

def PhysicalRecovery (q : Hash) (p : Place) (l : Layer) (J : MachineState → Prop) :=
  ∀ s, J s → s.pc = Batch.fullPC l → Environment l s →
    ∃ t k, Run q s t k ∧ k ≤ reserve l s + slots s ∧ End p l s t

theorem PhysicalSeek.run (search : PhysicalSeek q p l I J)
    (recover : PhysicalRecovery q p l J)
    (start : I s) (pc : AtSeek s l 1) (env : Environment l s) :
    ∃ t n, Run q s t n ∧ n ≤ reserve l s + slots s ∧ End p l s t := by
  generalize eq : slots s = fuel
  induction fuel using Nat.strong_induction_on generalizing s with
  | h fuel ih =>
    obtain ⟨u,n,path,price,tr,exit⟩ := search s start pc env
    have same := tr.slots_eq
    have state := tr.env env
    rcases exit with ⟨full,pending⟩ | ⟨stop,pos,cont⟩
    · obtain ⟨t,k,rest,bound,done⟩ := recover u pending full state
      exact ⟨t,_,path.trans rest,by omega,done.pre tr.frame⟩
    obtain ⟨v,k,used,limited,result⟩ := act q state stop
    rcases result with done | ⟨again,one,lt⟩
    · exact ⟨v,_,path.trans used,by omega,done.pre tr.frame⟩
    obtain ⟨next,seek⟩ := cont v again
    obtain ⟨t,j,rest,bound,done⟩ := ih (slots v) (by omega) next seek (again.env state) rfl
    rw [reserve_retry again pos] at bound
    exact ⟨t,_,path.trans (used.trans rest),by omega,
      done.pre (tr.frame.trans (kept again.done))⟩

#print axioms PhysicalSeek.run
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
