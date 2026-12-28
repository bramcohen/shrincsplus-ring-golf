import HT3LaunchThirdStore2752
import TopSeekPartner

/-! Statement and proofs; built by the lead before landing.

A third record has label word zero at its destination. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem ThirdRecord.zero_label {u : MachineState} {a : BitVec 256} (r : ThirdRecord u a) :
    TopSeek.label u 0x4bbe20 = 0 := by
  have z : extractWord32 (u.getMem 0x4bbe38) 0 = 0 :=
    BitVec.eq_of_toNat_eq (by first | simpa using r.label | exact r.label.trans rfl)
  have e : TopSeek.label u 0x4bbe20 = (extractWord32 (u.getMem 0x4bbe38) 0).zeroExtend 64 := by
    unfold TopSeek.label TopSeek.word
    rfl
  rw [e, z]
  rfl

#print axioms ThirdRecord.zero_label
end Alias29.U2752.HT3.Launch
