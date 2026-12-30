import HT3LazyJoin131RightBound
import HT3LaunchGroupFour2752

/-! Statement and proofs; built by the lead before landing.

A completed frame-131 node that starts after the completed pair of frame 263 extends back across that
pair: the destination of frame 131 is at most the destination of frame 263, so the node preserves the
writes of the pair. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s y z v : MachineState} {l r : Word} {ws w : List Word}

theorem join131_prepend_cross
    (pair : PairRun m h s y z (middle w 131) 263 l r 0x490de8)
    (out : Built m s z v (pairWrites 263 ++ middle w 131) ws 131 0x3ca650) :
    Built m s y v (middle w 131) (ws ++ pairWrites 263) 131 0x3ca650 :=
  out.prepend (other := pairWrites 263) (w := middle w 131) pair.toBuilt.preserved
    join131_right_bound

#print axioms join131_prepend_cross
end Alias29.U2752.HT3.Launch.Group
