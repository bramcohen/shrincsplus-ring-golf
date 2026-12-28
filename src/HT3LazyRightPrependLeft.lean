import HT3LazyRightLeftTipBound

/-! Statement and proofs; built by the lead before landing.

A completed node at frame 260 that starts after the left tip of frame 520 extends back across that
tip: the start word of frame 260 is the installed list address, at most the left tip destination, so
the left tip joins the preserved history. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s y t u f z : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem right_prepend_left (root : Loaded m h seed ra sp s)
    (left : Tip m h s y t upperWrites 520 0x4bc690)
    (tip : Tip m h s u f (rightWrites upperWrites 260) 521 0x4bc7f8)
    (child : Built m s t z (addr 520 :: upperWrites)
      ((parentWrites 260 ++ [addr 521]) ++ [addr 260 + 24]) 260 (word f (addr 260) 0)) :
    Built m s y z upperWrites (((parentWrites 260 ++ [addr 521]) ++ [addr 260 + 24]) ++ [addr 520])
      260 (word f (addr 260) 0) :=
  child.prepend (other := [addr 520]) left.toBuilt.preserved (right_left_tip_bound root tip)

#print axioms right_prepend_left
end Alias29.U2752.HT3.Launch.Group.Lazy
