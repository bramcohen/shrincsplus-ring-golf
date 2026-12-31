import SignHistoryBitmap
namespace Alias29.U2752.Signer.Scan.Bitmap
open RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752
open Uniform2752.Digest (Place)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
private theorem replaced (w : Word) (b : BitVec 8) {j k : Nat} (hj : j < 8) :
  extractByte (replaceByte w k b) j = if j = k then b else extractByte w j := by
 have ff (n : Nat) : (0xff#64).getLsbD n = decide (n < 8) := by
  change ((BitVec.allOnes 8).setWidth 64).getLsbD n = _
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  apply Bool.eq_iff_iff.mpr
  simp; omega
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 have small : j * 8 + i < 64 := by omega
 split
 · subst k
   simp only [extractByte, replaceByte, BitVec.truncate, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, ff]
   simp [small, hi, show i < 64 by omega]
 · rename_i ne
   rcases Nat.lt_or_gt_of_ne ne with lt|gt
   · have h : j*8+i < k*8 := by omega
     simp [extractByte, replaceByte, BitVec.truncate, small, h]
   · have h : 8 ≤ j*8+i-k*8 := by omega
     have sm : j*8+i-k*8 < 64 := by omega
     simp only [extractByte, replaceByte, BitVec.truncate, BitVec.zeroExtend,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, ff,
      BitVec.getLsbD_of_ge b _ h]
     simp [small, sm, Nat.not_lt.mpr h]
theorem byte_store (s : MachineState) (a c : Word) (b : BitVec 8) :
  (s.setByte c b).getByte a = if a = c then b else s.getByte a := by
 unfold MachineState.getByte MachineState.setByte
 by_cases e : alignToDword a = alignToDword c
 · have eq : byteOffset a = byteOffset c ↔ a = c := by
    constructor
    · intro h
      have z := congrArg BitVec.toNat e
      rw [byteOffset_eq, byteOffset_eq] at h
      rw [alignToDword_toNat, alignToDword_toNat] at z
      apply BitVec.eq_of_toNat_eq; omega
    · rintro rfl; rfl
   simp only [e, MachineState.getMem_setMem_eq,
    replaced _ _ (show byteOffset a < 8 by rw [byteOffset_eq]; omega), eq]
 · have ne : a ≠ c := fun h => e (congrArg _ h)
   simp only [MachineState.getMem_setMem_ne e, if_neg ne]
end Alias29.U2752.Signer.Scan.Bitmap
