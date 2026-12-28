import HT3LaunchFourthStore2752
import TopSeekPartner

/-! Statement and proofs; built by the lead before landing.

A tip record has label word zero at its destination. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem TipRecord.zero_label {u : MachineState} {dest : Word} {a : BitVec 256} (r : TipRecord u dest a) :
    TopSeek.label u dest = 0 := by
  have z : extractWord32 (u.getMem (dest + 24)) 0 = 0 :=
    BitVec.eq_of_toNat_eq (by first | simpa using r.label | exact r.label.trans rfl)
  have e : TopSeek.label u dest = (extractWord32 (u.getMem (dest + 24)) 0).zeroExtend 64 := by
    unfold TopSeek.label TopSeek.word
    rfl
  rw [e, z]
  rfl

#print axioms TipRecord.zero_label
end Alias29.U2752.HT3.Launch
