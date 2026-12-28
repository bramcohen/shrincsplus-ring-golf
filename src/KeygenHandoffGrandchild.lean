import KeygenHandoffCommon

/-! Statement and proofs; built by the lead before landing.

The header of the last grandchild holds at the h-free keygen handoff, from the installed heap and the
extra fields supplied by the common installation. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem Handoff0.grandchild {sk : SecretKey} {s : MachineState} (a : Handoff0 sk s) :
    HT3.Grandchild.Header s := by
  obtain ⟨_,_,_,heap,_,extra⟩ := a.common
  exact HT3.Grandchild.header heap extra

#print axioms Handoff0.grandchild
end Alias29.U2752.KeygenPath
