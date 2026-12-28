import HT3LazyJoin131LeftBound
import HT3LaunchGroupFour2752

/-! Statement and proofs; built by the lead before landing.

A completed frame-131 node that starts after the completed pair of frame 262 extends back across that
pair: the list destination of frame 131 is at most the destination of frame 262, so the node preserves
the writes of the whole group. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {s y z v : MachineState} {w : List Word}

theorem join131_prepend_left
    (left : Group.Built m s y z w (pairWrites 262) 262 0x490a40)
    (child : Group.Built m s z v (pairWrites 262 ++ w)
      ((parentWrites 131 ++ pairWrites 263) ++ [addr 131 + 24]) 131 0x3ca650) :
    Group.Built m s y v w (groupWrites 131) 131 0x3ca650 := by
  have step := child.prepend (other := pairWrites 262) (w := w) left.preserved join131_left_bound
  simpa [groupWrites, List.append_assoc] using step

#print axioms join131_prepend_left
end Alias29.U2752.HT3.Launch.Group
