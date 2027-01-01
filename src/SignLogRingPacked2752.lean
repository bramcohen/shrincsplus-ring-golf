import SignStoreRingRecord

/-! Read back both indices, cap and digit. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.RingMeta
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

theorem read_pair (old x y b : Word) (c z : BitVec 8) :
    extractHalfword (packed old x y b c z) 0 = x.truncate 16 ∧
    extractHalfword (packed old x y b c z) 1 = y.truncate 16 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [packed,fields,extractHalfword,BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,hi,decide_true,Bool.true_and] <;>
    interval_cases i <;> simp [replaceByte,replaceHalfword]

theorem read_digits (old x y b : Word) (c z : BitVec 8) :
    extractByte (packed old x y b c z) 5 = c ∧ extractByte (packed old x y b c z) 6 = z := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    rw [extractByte_getLsbD] <;> interval_cases i <;> simp [packed,replaceByte]

#print axioms read_pair
#print axioms read_digits
end Alias29.U2752.Signer.Scan.Stores.RingMeta
