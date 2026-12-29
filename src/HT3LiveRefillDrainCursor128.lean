import HT3LaunchRefill2752

/-! Statement and proofs; built by the lead before landing.

A refill at frame 128 has its cursor one slot past the start of the left run. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Refill.drain_cursor128 {p : MachineState} (r : Refill p) :
    TopSeek.word p (Frames.addr 128) 28 = TopSeek.word p (Frames.addr 256) 0 + 32 := by
  exact (r.cursor.trans (by decide +kernel : (0x48f470 : Word) = 0x48f450 + 32)).trans
    (congrArg (· + 32) r.left.symm)

#print axioms Refill.drain_cursor128
end Alias29.U2752.HT3.Launch.Group
