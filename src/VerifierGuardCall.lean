import VerifierForward2752
import EvaluatedHashStep
import ExecutionChargeAlgebra
namespace Alias29.U2752.Verifier.Forward
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 450000
open OracleComp
attribute [local irreducible] serial item
shrincs_block decrement := symRun {} (part 108 2) (pc 108) 2
shrincs_block special := symRun {} (part 110 1) (pc 110) 1
shrincs_block packet := symRun {} (part 111 14) (pc 111) 14
def firstSerial (s : MachineState) :=
 serial s + ((guardDigit s + 12) <<< (8 : Nat))
def firstRadix (s : MachineState) : Word := if s.getByte 5166 = 22 then 135 else 131
def firstWords (s : MachineState) : Nat → Word
 | 0 => header s
 | 1 => firstSerial s
 | 5 => s.getMem 8192 <<< (63 : Nat)
 | 6 => (s.getMem 8192 >>> (1 : Nat)) ||| (s.getMem 8200 <<< (63 : Nat))
 | 7 => (s.getMem 8200 >>> (1 : Nat)) ||| (s.getMem 8208 <<< (63 : Nat))
 | _ => 0
def firstQuery (s : MachineState) := ShrincsGolfCandidate.S2795.Wire.mkQuery 1 le_rfl (firstWords s)
variable {s t u : MachineState}
private theorem test (b : Word) (d : BitVec 8) :
  b + ((d.zeroExtend 64 + 12#64) <<< (8 : Nat)) = b + 8704#64 ↔ d = 22#8 := by
 rw [BitVec.add_right_inj]
 simp only [← BitVec.toNat_inj, BitVec.zeroExtend, BitVec.toNat_shiftLeft,
  BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
 have := d.isLt
 omega
theorem special_iff (s : MachineState) :
  firstSerial s = serial s + 8704 ↔ s.getByte 5166 = 22 :=
 test (serial s) (s.getByte 5166)
#print axioms special_iff
end Alias29.U2752.Verifier.Forward
