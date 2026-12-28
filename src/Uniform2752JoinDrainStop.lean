import Uniform2752JoinCreditShort

/-! Carry exact callback spending and separate the final offer from the left-list miss. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Recovery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores.UpperOffer (Entry Pair regs Snapshot)
open LowerFrames (seekPC)
open TopSeek (loc Span)
open LowerSeek (matchedIndex)
open TopCombine (Kept Valid Row Outer leftMore rightMore pointed)
open TopBatch (w read small)
open RingRows (Run)
open JoinSweep (Plan vector normalized rootTest remainingPairs stepAt)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {d s t u : MachineState} {l : Layer} {p : Place} {h : Hash} {a : Plan}
  {x y m i j : Nat} {xs ys : List Nat}

/-- A counted prefix of completed callbacks and uncharged search steps. -/
structure Prefix (h : Hash) (l : Layer) (s t : MachineState) (i : Nat) : Prop where
  run : Run h s t i
  frame : Preserved s t
  env : Environment l t
  positive : 0 < slots t
  debit : slots t + i = slots s

/-- Stop distinguishes a terminal callback from the no-more-rows
branch. A return code of zero alone does not distinguish them. -/
def Finish (h : Hash) (p : Place) (l : Layer) (s : MachineState) (n : Nat) :=
  ∃ v i t j, Prefix h l s v i ∧ Stop p l v ∧
    ((v.pc = (parent l).base ∧ i < n) ∨ (v.pc = (parent l).pc 55 ∧ i = n)) ∧
    Run h v t j ∧ j ≤ slots v ∧ End p l v t

theorem Prefix.step {k : Nat} (e : Steps image s k k t) (tr : Transfer s t)
    (env : Environment l s) (pos : 0 < slots s) : Prefix h l s t 0 :=
  ⟨.steps e,tr.frame,tr.env env,by rw [tr.slots_eq];exact pos,tr.slots_eq⟩

theorem Prefix.chain (a : Prefix h l s t i) (b : Prefix h l t u j) :
    Prefix h l s u (i+j) :=
  ⟨a.run.trans b.run,a.frame.trans b.frame,b.env,b.positive,by
    have := a.debit
    have := b.debit
    omega⟩

theorem Finish.pre {n : Nat} (done : Finish h p l t n) (pre : Prefix h l s t i) :
    Finish h p l s (i+n) := by
  obtain ⟨v,k,u,r,rest,stop,kind,path,le,ok⟩ := done
  refine ⟨v,_,u,r,pre.chain rest,stop,?_,path,le,ok⟩
  rcases kind with ⟨pc,lt⟩ | ⟨pc,eq⟩
  · exact .inl ⟨pc,by omega⟩
  · exact .inr ⟨pc,by omega⟩

theorem Finish.free {n k : Nat} (done : Finish h p l t n)
    (e : Steps image s k k t) (tr : Transfer s t)
    (env : Environment l s) (pos : 0 < slots s) : Finish h p l s n := by
  simpa only [Nat.zero_add] using done.pre (Prefix.step e tr env pos)


#print axioms Finish.pre

end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Recovery
