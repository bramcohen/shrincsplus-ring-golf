import VerifierGuardCall
namespace Alias29.U2752.Verifier.RingPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run atPart)
open OracleComp
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 750000
structure Label where
 lo : Word
 mid : Word
 hi : Word
def node (s : MachineState) : Label := ⟨s.getReg .x13,s.getReg .x14,s.getReg .x15⟩
def peer (s : MachineState) : Label := ⟨s.getReg .x16,s.getReg .x17,s.getReg .x18⟩
def row (s : MachineState) (i : Nat) := s.getMem (Forward.slot i)
def column (w : Word) := extractHalfword w 0
def cap (w : Word) := (extractByte w 5).toNat
def base (i : Nat) (w : Word) :=
 (BitVec.ofNat 64 i <<< (26 : Nat)) + ((column w).zeroExtend 64 <<< (14 : Nat)) + 256#64
def lane (i : Nat) (w : Word) := base i w + BitVec.ofNat 64 (256 * cap w)
def serial (s : MachineState) (i : Nat) :=
 let plain := lane i (row s i)
 if i = 1 then plain ||| s.getReg .x30 else plain
def extra (i : Nat) : Nat := if i = 1 then 1 else 0
variable {s t : MachineState} {i : Nat}
theorem base_nat (hi : i < 45) (w : Word) :
  (base i w).toNat = i*2^26 + (column w).toNat*2^14 + 256 := by
 have := (column w).isLt
 simp only [base,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,
  BitVec.zeroExtend,BitVec.toNat_setWidth,Nat.shiftLeft_eq]
 omega
theorem cap_shift (w : Word) :
  (extractByte w 5).zeroExtend 64 <<< (8 : Nat) = BitVec.ofNat 64 (256 * cap w) := by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_shiftLeft,BitVec.zeroExtend,BitVec.toNat_setWidth,Nat.shiftLeft_eq,
  Nat.mod_mul_mod,BitVec.toNat_ofNat,Nat.mul_comm 256]
 rfl
end Alias29.U2752.Verifier.RingPair
