import HT3LaunchEmptyRead2752
import HT3LaunchSecondInsert2752

/-! Statement and proofs; built by the lead before landing.

The empty update after the second pair keeps the cursor word of frame 257. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.inserted_cursor_read {m : Mode} {h : Hash} {s v t u : MachineState} {a : BitVec 256} (b : SecondPair m h s v t)
    (e : EmptyUpdate t u 0x48f7f8 0x4bbe20 0x4bbf88 a 1) :
    u.getMem (Frames.addr 257 + 24) = t.getMem (Frames.addr 257 + 24) :=
  e.keep (Frames.addr 257 + 24) (by rw [b.frame]; decide +kernel) (.inr (by decide +kernel))
    (.inl (by decide +kernel))

#print axioms SecondPair.inserted_cursor_read
end Alias29.U2752.HT3.Launch
