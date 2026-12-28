import HT3LiveSecondReturnFrame
import TopSeekCode

/-! Statement and proofs; built by the lead before landing.

After the first parent insertion following the second pair, the sibling of the frame register addresses a span of 64 bytes. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.inserted_other_span {m : Mode} {h : Hash} {s v t u : MachineState} {base : Word}
    {a : BitVec 256} (b : SecondPair m h s v t) (out : HT3.Matched.Inserted base t u a 0 1) :
    TopSeek.Span (u.getReg .x4 ^^^ 64) 64 := by
  rw [b.inserted_frame out]
  unfold TopSeek.Span
  decide

#print axioms SecondPair.inserted_other_span
end Alias29.U2752.HT3.Launch
