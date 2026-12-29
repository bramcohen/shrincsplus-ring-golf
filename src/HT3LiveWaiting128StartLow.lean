import HT3LaunchWaiting1282752

/-! Statement and proofs; built by the lead before landing.

The waiting state at frame 128 has a list start above the lowest list address. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Waiting128.start_low {u : MachineState} (a : Waiting128 u) :
    0xb2010 ≤ (TopSeek.word u (Frames.addr 128) 0).toNat := by
  rw [a.start]
  decide +kernel

#print axioms Waiting128.start_low
end Alias29.U2752.HT3.Launch.Group
