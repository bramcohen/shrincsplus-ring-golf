import HT3LazyComparedFrameRead
import HT3LazyComparedHitParent
import HT3LazyComparedHitEmptyUpdate
import HT3LazyComparedReturnedFrame

/-! Statement and proofs; built by the lead before landing.

After a comparison whose labels agree and the empty-parent insertion, the parent field of the frame is the parent address. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {v z u : MachineState} {j : Nat} {l r up dest base : Word}
  {a : BitVec 256} {p : Nat}

theorem Compared.hit_field (c : Compared m v z j l r)
    (hit : TopSeek.label v r = TopSeek.label v l) (e : EmptyParent v (addr j) up dest p)
    (left : TopHash.Span l 16) (right : TopHash.Span r 16)
    (out : Matched.Inserted base z u a 0 p) (update : EmptyUpdate z u dest l r a p) :
    TopSeek.field u 20 = up := by
  have par := c.hit_parent hit e left right
  have read := c.frame_read e update 16 (by decide) (by decide)
  rw [TopHash.parent, c.frame] at par
  rw [TopSeek.field, c.returned_frame out]
  change (extractWord32 (u.getMem (addr j + 16)) 1).zeroExtend 64 = up
  rw [read]
  exact par

#print axioms Compared.hit_field
end Alias29.U2752.HT3.Launch.Group
