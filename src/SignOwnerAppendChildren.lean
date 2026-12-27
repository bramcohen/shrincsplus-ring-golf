import OwnerLoopInsert2752
import HT3MatchedOutput2752
import SignLowerChildren

/-! Statement and proofs; built by the lead before landing.

After the owner loop has appended the fresh record and saved its pointer, the pair of children read
by the lower trail at the fresh slot is still the pair of the two registers x17 and x18 at the
start: the two stores of the use step stay outside the fresh record. -/
namespace Alias29.U2752.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopHash
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

variable {q : Hash} {b : Word} {r : Nat} {s t : MachineState} {n m : Nat}

theorem Appended.fresh16 (out : Appended q b r s t n m) (h : HT3.Matched.Table s n m)
    (apart : (slot s).toNat + 32 ≤ (TopCombine.used s).toNat) :
    ∃ u, t.getMem (slot s + 16) = u.getMem (slot s + 16) ∧
      ∃ a : BitVec 256, OwnerMatched.Inserted b r s u a n m := by
  obtain ⟨u,ins,regs,save⟩ := out.prior
  refine ⟨u, ?_, _, ins⟩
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
      rw [eq,alignToDword_toNat,(cursors h ins).1] at up
      omega
    have eq : t.getMem p = (TopCombine.inserted u (slot s)).getMem p := congrFun save.mem p
    rw [eq,TopCombine.inserted,WordMem.setWord32_eq,MachineState.getMem_setMem_ne field,
      WordMem.setWord32_eq,MachineState.getMem_setMem_ne arr]
  have d : (16 : Word).toNat = 16 := rfl
  apply keep <;> rw [BitVec.toNat_add_of_lt (by omega)] <;> omega

theorem Appended.children (out : Appended q b r s t n m) (h : HT3.Matched.Table s n m)
    (apart : (slot s).toNat + 32 ≤ (TopCombine.used s).toNat)
    (ha : (s.getReg .x17).toNat < 2^32) (hb : (s.getReg .x18).toNat < 2^32) :
    Signer.Scan.Lower.children t (slot s) = (s.getReg .x17, s.getReg .x18) := by
  obtain ⟨u,same,a,ins⟩ := out.fresh16 h apart
  apply Signer.Scan.Lower.children_eq ha hb
  · rw [same]; exact ins.record.left
  · rw [same]; exact ins.record.right

#print axioms Appended.fresh16
#print axioms Appended.children
end Alias29.U2752.OwnerLoop
