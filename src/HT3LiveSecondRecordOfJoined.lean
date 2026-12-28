import HT3LaunchEmptyRead2752
import HT3LaunchSecondInsert2752

/-! Statement and proofs; built by the lead before landing.

A joined record at the second table slot, with its packed value, is the second record. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem JoinedRecord.second {u : MachineState} {a : BitVec 256}
    (r : JoinedRecord u 0x48f7f8 0x4bbe20 0x4bbf88 a 1)
    (value : (u.getMem 0x48f7f8).toNat + 2^64 * (u.getMem (0x48f7f8 + 8)).toNat =
      a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120) :
    SecondRecord u a := by
  refine ⟨value, ?_, ?_, ?_, r.twin⟩
  · exact r.left.trans (by decide +kernel)
  · exact r.right.trans (by decide +kernel)
  · have z := r.label
    rw [Nat.mod_one] at z
    exact z

#print axioms JoinedRecord.second
end Alias29.U2752.HT3.Launch
