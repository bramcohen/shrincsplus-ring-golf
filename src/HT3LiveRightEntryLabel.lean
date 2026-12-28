import HT3LaunchRightStore2752
import TopSeekPartner

/-! Statement and proofs; built by the lead before landing.

A right entry state has label zero at the slot of its record. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.zero_label {m : Mode} {s u : MachineState} {a : BitVec 256} (e : RightEntry m s u a) :
    TopSeek.label u 0x4bbcb8 = 0 := by
  have h : extractWord32 (u.getMem 0x4bbcd0) 0 = 0 := BitVec.eq_of_toNat_eq (by simpa using e.label)
  change (extractWord32 (u.getMem 0x4bbcd0) 0).zeroExtend 64 = 0
  rw [h]
  rfl

#print axioms RightEntry.zero_label
end Alias29.U2752.HT3.Launch
