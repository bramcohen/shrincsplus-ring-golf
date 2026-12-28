import HT3LazyRightTipBound

/-! Statement and proofs; built by the lead before landing.

A completed node at frame 260 that starts at the end of the crossing of frame 260 extends back across
that crossing: the crossing changes only the step word of frame 260, which joins the writes. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {s t u z : MachineState} {d : Word}

theorem right_prepend_cross (cross : Crossed m s t u (addr 520 :: upperWrites) 260 0x4bc690)
    (child : Built m s u z (rightWrites upperWrites 260) (parentWrites 260 ++ [addr 521]) 260 d) :
    Built m s t z (addr 520 :: upperWrites)
      ((parentWrites 260 ++ [addr 521]) ++ [addr 260 + 24]) 260 d :=
  child.prepend (other := [addr 260 + 24]) (w := addr 520 :: upperWrites)
    (cross.preserves (by decide) d) le_rfl

#print axioms right_prepend_cross
end Alias29.U2752.HT3.Launch.Group.Lazy
