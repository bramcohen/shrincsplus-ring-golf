import HT3LazyJoin65LeftBound
import HT3LaunchGroupFour2752
import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

A completed frame-65 node that starts after the completed node of frame 130 extends back across it:
the list destination of frame 65 is at most the destination of frame 130, so the node preserves the writes
of the whole group of frame 130. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {s y z v : MachineState} {ws : List Word}

theorem join65_prepend_left
    (left : Built m s y z upperWrites (groupWrites 130) 130 0x3c7ef0)
    (child : Built m s z v (groupWrites 130 ++ upperWrites) ws 65 0x3238b0) :
    Built m s y v upperWrites (ws ++ groupWrites 130) 65 0x3238b0 :=
  child.prepend (other := groupWrites 130) (w := upperWrites) left.preserved join65_left_bound

#print axioms join65_prepend_left
end Alias29.U2752.HT3.Launch.Group
