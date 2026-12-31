import HT3LaunchRefill2752

/-! Statement and proofs; built by the lead before landing.

A refill at frame 128 leaves room for the retry before the frame limit. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Refill.retry_room128 {p : MachineState} (r : Refill p) :
    (TopSeek.word p (Frames.addr 128) 4).toNat < (((Frames.limit 128 (Frames.lists 128)).truncate 32).zeroExtend 64).toNat := by
  rw [r.finish]
  decide +kernel

#print axioms Refill.retry_room128
end Alias29.U2752.HT3.Launch.Group
