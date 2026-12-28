import HT3LazyJoin130LeftBound
import HT3LaunchGroupFour2752

/-! Statement and proofs; built by the lead before landing.

A completed frame-130 node that starts after the completed pair of frame 260 extends back across that
pair: the start word of frame 130 is at most the start word of frame 260, so the node preserves the
writes of the whole group. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s y u f z v : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem join130_prepend_left (root : Loaded m h seed ra sp s)
    (tip : Tip m h s u f (rightWrites upperWrites 260) 521 0x4bc7f8)
    (left : Built m s y z upperWrites (pairWrites 260) 260 (word f (addr 260) 0))
    (child : Built m s z v (pairWrites 260 ++ upperWrites)
      ((parentWrites 130 ++ pairWrites 261) ++ [addr 130 + 24]) 130 0x3c7ef0) :
    Built m s y v upperWrites (groupWrites 130) 130 0x3c7ef0 := by
  have step := child.prepend (other := pairWrites 260) (w := upperWrites) left.preserved
    (join130_left_bound root tip)
  simpa [groupWrites, List.append_assoc] using step

#print axioms join130_prepend_left
end Alias29.U2752.HT3.Launch.Group.Lazy
