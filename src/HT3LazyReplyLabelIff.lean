import HT3LaunchGroupDecision2752

/-! Statement and proofs; built by the lead before landing.

The two stored labels of the first comparison are equal exactly when the reduced replies of the two answers are equal. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
set_option autoImplicit false

variable {x : MachineState}

theorem stored_label_toNat {l r d : Word} {a : BitVec 256} (record : JoinedRecord x d l r a 16) :
    (TopSeek.label x d).toNat = replyLabel a := by
  change ((extractWord32 (x.getMem (d+24)) 0).zeroExtend 64).toNat = _
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)]
  exact record.label

theorem labels_eq_iff {a b : BitVec 256}
    (ra : JoinedRecord x 0x3c3030 0x48f450 0x48f7f8 a 16)
    (rb : JoinedRecord x 0x3c5790 0x48fba0 0x48ff48 b 16) :
    TopSeek.label x 0x3c5790 = TopSeek.label x 0x3c3030 ↔ replyLabel a = replyLabel b := by
  have ea := stored_label_toNat ra
  have eb := stored_label_toNat rb
  constructor
  · intro h
    rw [← ea, ← eb, h]
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [eb, ea, h]

#print axioms labels_eq_iff
end Alias29.U2752.HT3.Launch.Group
