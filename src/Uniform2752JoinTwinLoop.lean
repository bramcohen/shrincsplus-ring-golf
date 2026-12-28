import Uniform2752JoinTwinExit

/-! Complete the caller side of a marked lazy search. A surviving retry
can be charged against a strictly smaller slot count. Nothing about the
logical producer table or the child authentication trail is required. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Stores.UpperOffer (regs Snapshot)
open LowerFrames (seekPC)
open TopBatch (read small w)
open JoinSweep (Restored ModeZero AtSeek)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {l : Layer} {q : Hash} {s t : MachineState}


open Uniform2752.Digest (Place)
open Stores.UpperOffer.Callback (Veto)
open RingRows (Run)
variable {p : Place}


variable {I : MachineState → Nat → Prop} {budget : Nat}

def MarkedSearch (q : Hash) (l : Layer) (I : MachineState → Nat → Prop) :=
  ∀ s budget, I s budget → Environment l s → Veto s → AtSeek s l 1 →
    ∃ u work left, Run q s u work ∧ work + left ≤ budget ∧ Transfer s u ∧
      ((u.pc = Batch.fullPC l ∧ u.getReg .x3 = 0xb2000 ∧ Veto u) ∨
        (MarkedOffer l u ∧ ∀ t, Again q l u t → I t left))

theorem MarkedSearch.run (search : MarkedSearch q l I) (start : I s budget)
    (env : Environment l s) (bad : Veto s) (pc : AtSeek s l 1) (p : Place) :
    ∃ t n, Run q s t n ∧ n ≤ budget + slots s ∧ End p l s t := by
  generalize eq : slots s = fuel
  induction fuel using Nat.strong_induction_on generalizing s budget with
  | h fuel ih =>
    obtain ⟨u,c,r,path,price,tr,next⟩ := search s budget start env bad pc
    have state := tr.env env
    have same := tr.slots_eq
    rcases next with ⟨full,ctrl,veto⟩ | ⟨offer,cont⟩
    · obtain ⟨t,close,done,_⟩ := Batch.marked_full full ctrl veto state q p
      exact ⟨t,_,path.trans close,by omega,done.pre tr.frame⟩
    obtain ⟨v,k,used,limited,result⟩ := act q state (offer.stop p)
    rcases result with done | ⟨again,one,lt⟩
    · exact ⟨v,_,path.trans used,by omega,done.pre tr.frame⟩
    obtain ⟨mark,seek⟩ := again.marked offer.veto offer.root offer.base
    obtain ⟨t,j,rest,bound,done⟩ := ih (slots v) (by omega) (cont v again)
      (again.env state) mark seek rfl
    exact ⟨t,_,path.trans (used.trans rest),by omega,
      done.pre (tr.frame.trans (kept again.done))⟩

#print axioms MarkedSearch.run
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
