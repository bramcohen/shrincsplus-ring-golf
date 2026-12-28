import HT3LaunchSecondPair2752

/-! Statement and proofs; built by the lead before landing.

In the second pair state, the frame register addresses an aligned span of 64 bytes. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.node_span {m : Mode} {h : Hash} {s v t : MachineState} (b : SecondPair m h s v t) :
    TopHash.Span (t.getReg .x4) 64 := by
  rw [b.frame]
  constructor <;> decide

#print axioms SecondPair.node_span
end Alias29.U2752.HT3.Launch
