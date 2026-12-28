import HT3LazyRightPrependTip
import HT3LazyRightPrependCross
import HT3LazyRightPrependLeft

/-! Statement and proofs; built by the lead before landing.

The completed frame-260 child after the right tip of frame 521 extends back across that tip, the
crossing of frame 260 and the left tip of frame 520: it becomes a completed node from the start of the
left tip, preserving the writes of the whole pair. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s y t u f z : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem right_pair_assembly (root : Loaded m h seed ra sp s)
    (left : Tip m h s y t upperWrites 520 0x4bc690)
    (cross : Crossed m s t u (addr 520 :: upperWrites) 260 0x4bc690)
    (tip : Tip m h s u f (rightWrites upperWrites 260) 521 0x4bc7f8)
    (child : Built m s f z ([addr 521] ++ rightWrites upperWrites 260) (parentWrites 260) 260
      (word f (addr 260) 0)) :
    Built m s y z upperWrites (pairWrites 260) 260 (word f (addr 260) 0) := by
  have step := right_prepend_left root left tip
    (right_prepend_cross cross (right_prepend_tip root tip child))
  simpa [pairWrites, List.append_assoc] using step

#print axioms right_pair_assembly
end Alias29.U2752.HT3.Launch.Group.Lazy
