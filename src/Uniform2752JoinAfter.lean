import Uniform2752JoinIssue

/-! Matched stores preserve the suspended STEP and CUR. Mode zero
resumes the caller and mode one continues the current prefix. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinReuse (Pair)
open OwnerMatched (Inserted)
open HT3.Matched (Table)
open TopSeek (stateAddr loc)
open TopHash (start slot)
open JoinLoop (fieldNat)
open JoinContinue (Stored)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

variable {s t : MachineState} {b : Word} {i n m nx ny cap p : Nat}
  {test : Pair → Bool} {out : List Pair} {ans : BitVec 256}

theorem after (h : Table s n m) (u : Inserted b i s t ans n m) (keep : JoinExtend.Kept s t)
    (st : Stored s test nx ny cap p out) :
    Stored t test nx ny cap p out ∧
    (s.getReg .x7 = 0 → t.pc = loc b 18) ∧ (s.getReg .x7 = 1 → t.pc = b) := by
  have before := h.before
  have count := h.count
  have low := h.space.nodeFrame.lo
  have pos : (stateAddr s).toNat = (s.getReg .x4).toNat+24 := by
    rw [stateAddr,BitVec.toNat_add]
    change ((s.getReg .x4).toNat+24)%2^64 = _
    have := (start s).isLt
    omega
  have same : stateAddr t = stateAddr s := by rw [stateAddr,stateAddr,u.regs .x4 (by decide)]
  have mem := keep (stateAddr s) (.inr (by omega)) (by
    intro eq
    rw [eq] at pos
    omega) (.inl (by omega))
  refine ⟨?_,?_,?_⟩
  · unfold Stored fieldNat
    rw [same,mem]
    exact st
  · intro mode
    rw [u.pc,OwnerMatched.destination,mode,if_pos rfl]
  · intro mode
    rw [u.pc,OwnerMatched.destination,mode,if_neg (by decide),if_pos rfl]

#print axioms after
end Alias29.U2752.JoinPick
