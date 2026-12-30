import HT3LazyComparedHitSlot
import HT3LazyComparedHitReady
import HT3LaunchEmptyRead2752

/-! Statement and proofs; built by the lead before landing.

A comparison whose two labels agree, followed by the empty-parent insertion, gives the empty update of the matched record. -/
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

theorem Compared.hit_empty_update (c : Compared m v z j l r)
    (hit : TopSeek.label v r = TopSeek.label v l) (e : EmptyParent v (addr j) up dest p)
    (left : TopHash.Span l 16) (right : TopHash.Span r 16)
    (out : Matched.Inserted base z u a 0 p) : EmptyUpdate z u dest l r a p := by
  have pair := c.hit_pair hit
  have ready := c.hit_ready hit e left right
  exact read_empty out (c.hit_slot hit e left right) pair.left pair.right ready.nodeFrame.lo

#print axioms Compared.hit_empty_update
end Alias29.U2752.HT3.Launch.Group
