import HT3LazyRightTipBound

/-! Statement and proofs; built by the lead before landing.

A completed node at frame 260 that starts at the end of the right tip of frame 521 extends across that
tip: its start word at frame 260 is the installed list address, which is at most the tip destination,
so the tip joins the preserved history. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u f z : MachineState} {seed : BitVec 128} {ra sp : Word}
  {w ws : List Word}

theorem right_prepend_tip (root : Loaded m h seed ra sp s)
    (tip : Tip m h s u f (rightWrites upperWrites 260) 521 0x4bc7f8)
    (child : Built m s f z ([addr 521] ++ w) ws 260 (word f (addr 260) 0)) :
    Built m s u z w (ws ++ [addr 521]) 260 (word f (addr 260) 0) :=
  child.prepend tip.toBuilt.preserved (right_tip_bound root tip)

#print axioms right_prepend_tip
end Alias29.U2752.HT3.Launch.Group.Lazy
