import HT3MatchedUse2752

/-! When the output list follows the fresh slot, appending its
pointer preserves the entire inserted record and any twin flags. -/

namespace Alias29.U2752.HT3.Matched
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopHash
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

variable {b : Word} {s t : MachineState} {m n : Nat} {a : BitVec 256}

theorem Appended.fields (out : Appended b s t a n m) (h : Table s n m)
    (apart : (slot s).toNat + 32 ≤ (TopCombine.used s).toNat) :
    Record s t a m ∧ Twins s t a n := by
  obtain ⟨u,ins,regs,save⟩ := out.prior
  obtain ⟨record,twins⟩ := ins.fields h
  have before := h.before
  have limit := h.count
  have hi := h.space.dest.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  have keep (p : Word) (lo : (start s).toNat ≤ p.toNat)
      (up : p.toNat + 8 ≤ (TopCombine.used s).toNat) : t.getMem p = u.getMem p := by
    have field : p ≠ alignToDword (u.getReg .x4 + 52) := by
      intro eq
      rw [eq,alignToDword_toNat,ins.regs .x4 (by decide),
        BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat + 52 < 2^64; omega),
        show (52 : Word).toNat = 52 from rfl] at lo
      omega
    have arr : p ≠ alignToDword (TopCombine.used u) := by
      intro eq
      rw [eq,alignToDword_toNat,(ins.cursors h).1] at up
      omega
    have eq : t.getMem p = (TopCombine.inserted u (slot s)).getMem p := congrFun save.mem p
    rw [eq,TopCombine.inserted,WordMem.setWord32_eq,MachineState.getMem_setMem_ne field,
      WordMem.setWord32_eq,MachineState.getMem_setMem_ne arr]
  have fresh (d : Word) (hd : d.toNat ≤ 24) :
      t.getMem (slot s + d) = u.getMem (slot s + d) := by
    apply keep <;> rw [BitVec.toNat_add_of_lt (by omega)] <;> omega
  have top := fresh 24 (by decide)
  refine ⟨⟨(keep _ (by omega) (by omega)).trans record.lo,
    (fresh 8 (by decide)).trans record.hi,
    by rw [fresh 16 (by decide),record.left],by rw [fresh 16 (by decide),record.right],
    by rw [top,record.label]⟩,?_⟩
  unfold Twins
  rw [regs .x26 (by decide),top]
  rcases twins with absent | ⟨i,lt,first,eq,reg,prior,last⟩
  · exact .inl absent
  · refine .inr ⟨i,lt,first,eq,reg,?_,last⟩
    have addr := h.old lt
    have pos : (old s i+24).toNat = (old s i).toNat + 24 := by
      rw [BitVec.toNat_add_of_lt (by change (old s i).toNat + 24 < 2^64; omega)]; rfl
    rw [keep _ (by omega) (by omega),prior]

#print axioms Appended.fields
end Alias29.U2752.HT3.Matched
