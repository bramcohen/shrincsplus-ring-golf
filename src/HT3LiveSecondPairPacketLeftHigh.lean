import HT3LaunchSecondTable2752

/-! Statement and proofs; built by the lead before landing.

The pair packet word 3 is the high half of the left record of the second pair. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem SecondPair.packet_left_high {m : Mode} {h : Hash} {s v t : MachineState}
    (b : SecondPair m h s v t) :
    TopHash.pairWords t 3 = t.getMem 0x4bbe28 := by
  simp only [TopHash.pairWords]
  exact congrArg t.getMem ((congrArg (· + 8) b.left).trans (by decide +kernel))

#print axioms SecondPair.packet_left_high
end Alias29.U2752.HT3.Launch
