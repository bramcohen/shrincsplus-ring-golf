import VerifierRowSetup
namespace Alias29.U2752.Verifier.RingSibling
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run slot slot_nat)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000
open Forward (item packed fields bits reduce next ownIndex digitAt)
def ofField (v : Nat) : Label :=
 ⟨BitVec.ofNat 64 v, BitVec.ofNat 64 (v / 2^64), BitVec.ofNat 64 (v / 2^128)⟩
theorem mark_of_record {s : MachineState} {i v : Nat}
  (a : Combine.record s (Combine.slot 0x2000 (i+1)) = v) : mark s i = ofField v := by
 obtain ⟨lo,mid,hi⟩ := Combine.readback a
 have h : (v / 2^128) < 2^64 := by rw [← hi]; exact BitVec.isLt _
 unfold mark ofField
 congr 1 <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat]
 · exact lo
 · exact mid
 · rw [Nat.mod_eq_of_lt h]
   exact hi
#print axioms mark_of_record
end Alias29.U2752.Verifier.RingSibling
