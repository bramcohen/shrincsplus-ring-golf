import SignOwnerFirstPacket
import SignOwnerThirdPacket

/-! Statement and proofs; built by the lead before landing.

The insertion of the first parent writes only its own record and the end pointer: every word of
every other list record is unchanged. The left, right and third records of each owner height lie
outside the record of the parent and outside the frame of the node, so their words at the offsets
0, 8 and 24 survive the insertion of the first menu and of the third menu. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

variable {h : Height} {q : Hash} {s t : MachineState}

theorem Joined.keep_outside (a : Joined h q s t) (x : Word) (low : 0x2060 ≤ x.toNat)
    (node : x ≠ h.parentPtr)
    (apart : x.toNat < h.parentRecord.toNat ∨ h.parentRecord.toNat + 32 ≤ x.toNat) :
    t.getMem x = s.getMem x :=
  a.inserted.mem x (Or.inr low) (by rw [(a.inserted.regs .x4 (by decide)).symm.trans a.node]; exact node)
    (by rw [a.dst]; exact apart) (by intro i hi; omega)

#print axioms Joined.keep_outside
end Alias29.U2752.Signer.Scan.Stores.Owner

namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores
open Owner (Height)
set_option autoImplicit false

theorem ThirdJoined.keep_outside {h : Height} {q : Hash} {s t : MachineState}
    (a : ThirdJoined h q s t) (x : Word) (low : 0x2060 ≤ x.toNat)
    (node : x ≠ h.parentPtr)
    (apart : x.toNat < h.parentRecord.toNat ∨ h.parentRecord.toNat + 32 ≤ x.toNat) :
    t.getMem x = s.getMem x :=
  a.inserted.mem x (Or.inr low) (by rw [(a.inserted.regs .x4 (by decide)).symm.trans a.node]; exact node)
    (by rw [a.dst]; exact apart) (by intro i hi; omega)

theorem owner_record_apart (h : Height) :
    ∀ r ∈ [h.leftRecord, h.rightRecord, thirdRecord h], ∀ k : Nat, (k = 0 ∨ k = 8 ∨ k = 24) →
      0x2060 ≤ (r + BitVec.ofNat 64 k).toNat ∧ r + BitVec.ofNat 64 k ≠ h.parentPtr ∧
      ((r + BitVec.ofNat 64 k).toNat < h.parentRecord.toNat ∨
        h.parentRecord.toNat + 32 ≤ (r + BitVec.ofNat 64 k).toNat) := by
  intro r hr k hk
  cases h <;> simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr <;>
    rcases hr with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> decide

#print axioms ThirdJoined.keep_outside
#print axioms owner_record_apart
end Alias29.U2752.Signer.Scan.Attached.Route
