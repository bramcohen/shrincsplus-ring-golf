import SignRingRun2752
import TopBatchCode2752

/-! The list proofs track a pair of 32-bit reads at every aligned
machine word. Unaligned or out-of-range keys of the memory function
are never written by any checked instruction or HASH. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (w small)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {s t u : MachineState} {h : Hash} {x : Word} {n : Nat}

def InMemory (x : Word) := x.toNat % 8 = 0 ∧ x.toNat + 8 ≤ 2^24

private theorem checked {a : Word} {k : Nat} (v : accessValid a k = true) :
    a.toNat + k ≤ 2^24 ∧ a.toNat % k = 0 := by
  obtain ⟨hi,al⟩ := (Bool.and_eq_true _ _).mp v
  exact ⟨of_decide_eq_true hi,of_decide_eq_true al⟩

private theorem instruction (s : MachineState) (ins : Instr)
    (valid : memoryArgumentsValid s ins = true) (plain : ∀ a b, ins ≠ .CSRS a b)
    (outside : ¬ InMemory x) :
    (execInstrBr s ins).getMem x = s.getMem x := by
  cases ins <;> simp only [execInstrBr,MachineState.getMem_setPC,MachineState.getMem_setReg]
  all_goals try solve | split <;> rfl
  all_goals try solve | exact (plain _ _ rfl).elim
  all_goals
    simp only [memoryArgumentsValid,memAccess] at valid
    have ok := checked valid
    apply MachineState.getMem_setMem_ne
    rintro rfl
    apply outside
    unfold InMemory
    first | exact ⟨ok.2,ok.1⟩ | rw [alignToDword_toNat]; omega

private theorem ordinary {i : Instruction} (op : ordinaryStep s i = some t)
    (outside : ¬ InMemory x) : t.getMem x = s.getMem x := by
  cases i with
  | word | sraiw => cases op; simp only [MachineState.getMem_setPC,MachineState.getMem_setReg]
  | base ins =>
    have plain : ∀ a b, ins ≠ .CSRS a b := by rintro _ _ rfl; cases op
    unfold ordinaryStep at op
    split at op <;> try contradiction
    split at op <;> try contradiction
    cases op
    exact instruction _ _ (by assumption) (by grind) outside

private theorem writes (s : MachineState) (a : Word) (ws : List Word)
    (al : a.toNat % 8 = 0) (hi : a.toNat + 8*ws.length ≤ 2^24) (outside : ¬ InMemory x) :
    (s.writeWords a ws).getMem x = s.getMem x := by
  induction ws generalizing a s with
  | nil => rfl
  | cons y ys ih =>
    rw [List.length_cons] at hi
    have add : (a+8).toNat = a.toNat + 8 := by
      rw [BitVec.toNat_add,show (8:Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
    rw [MachineState.writeWords,ih _ _ (by omega) (by omega)]
    exact MachineState.getMem_setMem_ne (by rintro rfl; exact outside ⟨al,by omega⟩)

/-- Checked instructions preserve all memory-function keys outside the
aligned doublewords of the machine, independently of the image. -/
theorem steps_outside {im : Image} {k c : Nat} (st : Steps im s k c t)
    (outside : ¬ InMemory x) : t.getMem x = s.getMem x := by
  induction st with
  | refl => rfl
  | step _ op _ ih => exact ih.trans (ordinary op outside)

theorem hash_outside (valid : hashArgumentsValid s = true) (a : BitVec 256)
    (outside : ¬ InMemory x) : (writeHash s a).getMem x = s.getMem x := by
  simp only [hashArgumentsValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,
    MEMORY_BYTES] at valid
  rw [writeHash,MachineState.getMem_setPC]
  exact writes _ _ _ valid.1.2 (of_decide_eq_true valid.2) outside

theorem outside_mem (r : RingRows.Run h s t n) (outside : ¬ InMemory x) :
    t.getMem x = s.getMem x := by
  induction r with
  | steps e => exact steps_outside e outside
  | hash _ _ valid _ => exact hash_outside valid _ outside
  | trans _ _ a b => exact b.trans a

private theorem both (a b : Word) (lo : extractWord32 a 0 = extractWord32 b 0)
    (hi : extractWord32 a 1 = extractWord32 b 1) : a = b := by
  have l := congrArg BitVec.toNat lo
  have h := congrArg BitVec.toNat hi
  simp [extractWord32,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at l h
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  have := b.isLt
  omega

theorem mem_of_halves (ok : InMemory x)
    (lo : TopBatch.read t x.toNat = TopBatch.read s x.toNat)
    (hi : TopBatch.read t (x.toNat+4) = TopBatch.read s (x.toNat+4)) :
    t.getMem x = s.getMem x := by
  obtain ⟨al,lim⟩ := ok
  have a : alignToDword x = x := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,al,Nat.sub_zero]
  have b : alignToDword (w (x.toNat+4)) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,small (by omega)]
    omega
  unfold TopBatch.read MachineState.getWord32 at lo hi
  rw [show w x.toNat = x by simp [w],a,byteOffset_eq,al] at lo
  rw [b,byteOffset_eq,small (by omega),show (x.toNat+4)%8 = 4 by omega] at hi
  exact both _ _ (BitVec.eq_of_toNat_eq lo) (BitVec.eq_of_toNat_eq hi)

/-- Lift a frame proved for 32-bit reads to the actual memory function. -/
theorem mem_of_reads (run : RingRows.Run h s t n)
    (reads : InMemory x → TopBatch.read t x.toNat = TopBatch.read s x.toNat ∧
      TopBatch.read t (x.toNat+4) = TopBatch.read s (x.toNat+4)) :
    t.getMem x = s.getMem x := by
  by_cases ok : InMemory x
  · obtain ⟨lo,hi⟩ := reads ok
    exact mem_of_halves ok lo hi
  exact outside_mem run ok

end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
