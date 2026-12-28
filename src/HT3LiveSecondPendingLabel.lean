import HT3LaunchReturnSource2752

/-! Statement and proofs; built by the lead before landing.

The pending state at frame 128 has the label of its first record at zero. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem Pending128.zero_label {m : Mode} {h : Hash} {s u : MachineState} (pending : Pending128 m h s u) :
    TopSeek.label u 0x48f450 = 0 := by
  obtain ⟨_,_,_,_,_,left⟩ := pending.record
  exact left.zero

#print axioms Pending128.zero_label
end Alias29.U2752.HT3.Launch
