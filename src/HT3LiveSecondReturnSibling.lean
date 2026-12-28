import HT3LiveSecondReturnFrame
import HT3LaunchReturnSource2752

/-! Statement and proofs; built by the lead before landing.

After the first parent insertion following the second pair, the start word of the sibling frame is
the pending start. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.inserted_sibling_start {m : Mode} {h : Hash} {s v t u : MachineState}
    {base : Word} {a : BitVec 256} (b : SecondPair m h s v t)
    (out : HT3.Matched.Inserted base t u a 0 1) (pending : Pending128 m h s u) :
    TopSeek.word u (u.getReg .x4 ^^^ 64) 0 = 0x48f450 := by
  have sib : Frames.addr 257 ^^^ 64 = Frames.addr 256 := by decide +kernel
  rw [b.inserted_frame out, sib]
  exact pending.start

#print axioms SecondPair.inserted_sibling_start
end Alias29.U2752.HT3.Launch
