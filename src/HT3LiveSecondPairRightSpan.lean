import HT3LaunchSecondPair2752

/-! Statement and proofs; built by the lead before landing.

In the second pair state, the right register addresses an aligned span of 16 bytes. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.right_span {m : Mode} {h : Hash} {s v t : MachineState} (b : SecondPair m h s v t) :
    TopHash.Span (t.getReg .x18) 16 := by
  rw [b.right]
  constructor <;> decide

#print axioms SecondPair.right_span
end Alias29.U2752.HT3.Launch
