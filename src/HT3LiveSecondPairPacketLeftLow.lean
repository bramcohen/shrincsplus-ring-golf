import HT3LaunchSecondTable2752

/-! Statement and proofs; built by the lead before landing.

The pair packet word 2 is the low half of the left record of the second pair. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem SecondPair.packet_left_low {m : Mode} {h : Hash} {s v t : MachineState}
    (b : SecondPair m h s v t) :
    TopHash.pairWords t 2 = t.getMem 0x4bbe20 := by
  simp only [TopHash.pairWords]
  rw [b.left]

#print axioms SecondPair.packet_left_low
end Alias29.U2752.HT3.Launch
