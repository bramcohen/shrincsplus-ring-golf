import SignLogRingDigits2752

/-! Read the stored decoder digits at the offsets used by the ring.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Fields (merge4 nib)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

def four (x : Word) (k : ℕ) : BitVec 8 := nib (x >>> (4*k))

theorem ordinary_bytes (old x y : Word) (i : ℕ) (hi : i < 8) :
    extractByte (merge4 (merge4 old x 0 false) y 4 false) i =
      if i < 4 then four x i else four y (i-4) := by
  interval_cases i <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro b hb <;>
    rw [extractByte_getLsbD] <;> interval_cases b <;>
    simp [merge4,replaceByte,four,nib]

theorem end_bytes (old x y : Word) (i : ℕ) (hi : i < 7) :
    extractByte (merge4 (merge4 old y 4 true) x 0 false) i =
      if i < 4 then four x i else if i < 6 then four y (i-4)
      else ((y >>> (8:Nat)) &&& 31#64).truncate 8 := by
  interval_cases i <;> apply BitVec.eq_of_getLsbD_eq <;> intro b hb <;>
    rw [extractByte_getLsbD] <;> interval_cases b <;>
    simp [merge4,replaceByte,four,nib]

#print axioms ordinary_bytes
#print axioms end_bytes
end Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits
