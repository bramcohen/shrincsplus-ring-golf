import HT3LiveSecondReturnParentRead
import HT3LiveSecondReturnFrame
import HT3LaunchEmptyRead2752
import HT3LaunchSecondInsert2752

/-! Statement and proofs; built by the lead before landing.

After the first parent insertion following the second pair, the parent field of the frame register is the address of frame 128. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.inserted_parent_field {m : Mode} {h : Hash} {s v t u : MachineState}
    {base : Word} {a : BitVec 256} (b : SecondPair m h s v t) (tab : SecondTable t)
    (out : Matched.Inserted base t u a 0 1) : TopSeek.field u 20 = Frames.addr 128 := by
  have e := read_empty out tab.slot b.left b.right tab.ready.nodeFrame.lo
  have h20 : Frames.addr 257 + alignToDword (BitVec.ofNat 64 20) = Frames.addr 257 + 16 := by
    decide +kernel
  have par := tab.parent
  unfold TopHash.parent at par
  rw [b.frame] at par
  unfold TopSeek.field
  rw [b.inserted_frame out]
  unfold TopSeek.word
  rw [h20, b.inserted_parent_read e]
  exact par

#print axioms SecondPair.inserted_parent_field
end Alias29.U2752.HT3.Launch
