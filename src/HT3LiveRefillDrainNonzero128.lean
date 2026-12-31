import HT3LaunchRefill2752

/-! Statement and proofs; built by the lead before landing.

A refill at frame 128 has a nonzero cursor. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Refill.drain_nonzero128 {p : MachineState} (r : Refill p) :
    TopSeek.word p (Frames.addr 128) 28 ≠ 0 := by
  exact fun h => absurd (r.cursor.symm.trans h) (by decide +kernel)

#print axioms Refill.drain_nonzero128
end Alias29.U2752.HT3.Launch.Group
