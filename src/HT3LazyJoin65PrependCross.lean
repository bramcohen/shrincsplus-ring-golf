import HT3LazyCross65Bridge
import HT3LaunchGroupJoin2752

/-! Statement and proofs; built by the lead before landing.

A completed frame-65 child over the across writes of the completed frame-130 history extends back across
the crossing of frame 65 and the kept descent, adding the step word of frame 65 to its writes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek (code)
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {s x y z v : MachineState} {l : Word} {ws : List Word}

theorem join65_prepend_cross
    (cross : Crossed m s z x (parentWrites 130 ++
      (pairWrites 261 ++ middle upperWrites 130)) 65 l)
    (kept : TopSeek.Kept x y)
    (child : Built m s y v (across (parentWrites 130 ++
      (pairWrites 261 ++ middle upperWrites 130)) 65) ws 65 0x3238b0) :
    Built m s z v (parentWrites 130 ++
      (pairWrites 261 ++ middle upperWrites 130)) (ws ++ [addr 65 + 24]) 65 0x3238b0 :=
  child.prepend (other := [addr 65 + 24]) (w := parentWrites 130 ++
      (pairWrites 261 ++ middle upperWrites 130)) (cross65_bridge cross kept) le_rfl

#print axioms join65_prepend_cross
end Alias29.U2752.HT3.Launch.Group
