import Alias29FieldRank
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot Digest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 50000
theorem indexFront {s : MachineState} {a : BitVec 256} (h : Check.Words s a)
    (g : good (limbs (answer a))) :
    (front s).toNat = limbsV ⟨answer a,g⟩/5265 := by
  have e : front s = rv64_divu (xv a) 5265 := by
    rw [front,h.2.1, takeBits _ _ _ (by decide)]
    rfl
  rw [e]
  exact congrArg (fun n => n / 5265) (xv_nat a)

theorem indexMid {s : MachineState} {a : BitVec 256} (h : Check.Words s a)
    (g : good (limbs (answer a))) :
    mid s = two ⟨answer a,g⟩ := by
  have w : limbW s = xw a := by rw [limbW,h.2.2.1,takeBits _ _ _ (by decide)];rfl
  have z : limbZ s = xz a := by rw [limbZ,h.2.2.2,takeBits _ _ _ (by decide)];rfl
  rw [mid,w,z,xw_nat,xz_nat]
  rfl

theorem bytes (base : Word) {s : MachineState} {a : BitVec 256}
    (h : Check.Words s a) (g : good (limbs (answer a)))
    (ha : At s 16760832 alphabet) (hr : At s 16775792 ro) :
    (suffix0 base s).mem =
      serialize (st0 base s).mem (Alphabet.decode (payloadRank ⟨answer a,g⟩)) := by
  have e : s.getMem 16776328 = radix := roWord hr 3 (by decide)
  rw [collect base s (bank ha) e,indexFront h g,indexMid h g,serializeEq]
#print axioms bytes
end Alias29.Images.Fields
