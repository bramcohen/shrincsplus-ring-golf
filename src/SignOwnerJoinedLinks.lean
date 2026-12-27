import SignOwnerFirstPacket
import SignOwnerThirdPacket
import SignLowerPick

/-! Statement and proofs; built by the lead before landing.

After the insertion of the first parent, the two 32-bit words stored at the offset 16 of its record
are the pointers to the two records of the pair, so the pair `Scan.Lower.children` reads at the parent
record is exactly the pair of records: the left and right records for the first menu, and the third
record with the right record for the third menu. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

private theorem zext_trunc_lt {x : Word} (h : x.toNat < 2^32) :
    (x.truncate 32).zeroExtend 64 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
  exact Nat.mod_eq_of_lt (by omega)

variable {h : Height} {q : Hash} {s t : MachineState}

theorem Joined.children (a : Joined h q s t) :
    Scan.Lower.children t h.parentRecord = (h.leftRecord, h.rightRecord) := by
  have l : h.leftRecord.toNat < 2^32 := by cases h <;> decide
  have r : h.rightRecord.toNat < 2^32 := by cases h <;> decide
  unfold Scan.Lower.children
  dsimp only
  rw [a.left, a.right, zext_trunc_lt l, zext_trunc_lt r]

#print axioms Joined.children
end Alias29.U2752.Signer.Scan.Stores.Owner

namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Stores
open Owner (Height)
set_option autoImplicit false

private theorem zext_trunc_lt' {x : Word} (h : x.toNat < 2^32) :
    (x.truncate 32).zeroExtend 64 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
  exact Nat.mod_eq_of_lt (by omega)

theorem ThirdJoined.children {h : Height} {q : Hash} {s t : MachineState}
    (a : ThirdJoined h q s t) :
    Scan.Lower.children t h.parentRecord = (thirdRecord h, h.rightRecord) := by
  have l : (thirdRecord h).toNat < 2^32 := by cases h <;> decide
  have r : h.rightRecord.toNat < 2^32 := by cases h <;> decide
  unfold Scan.Lower.children
  dsimp only
  rw [a.left, a.right, zext_trunc_lt' l, zext_trunc_lt' r]

#print axioms ThirdJoined.children
end Alias29.U2752.Signer.Scan.Attached.Route
