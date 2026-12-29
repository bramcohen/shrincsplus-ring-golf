import HT3LaunchWaiting1282752

/-! Statement and proofs; built by the lead before landing.

A kept seek step keeps the waiting state of frame 128. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Kept.waiting128 {q u : MachineState} (k : TopSeek.Kept q u) (w : Waiting128 q) :
    Waiting128 u :=
  w.move fun p _ => congrFun k.mem p

#print axioms Kept.waiting128
end Alias29.U2752.HT3.Launch.Group
