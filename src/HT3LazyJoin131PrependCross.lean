import HT3LazyCross131Bridge

/-! Statement and proofs; built by the lead before landing.

A completed frame-131 child over the middle writes extends back across the crossing of frame 131 and
the kept descent, adding the step word of frame 131 to its writes and the pair of frame 262 to the
history. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek (code)
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {s x y z v : MachineState} {l : Word} {ws : List Word}

theorem join131_prepend_cross
    (cross : Crossed m s z x (pairWrites 262 ++ across (parentWrites 130 ++
      (pairWrites 261 ++ middle upperWrites 130)) 65) 131 l)
    (kept : TopSeek.Kept x y)
    (child : Built m s y v (middle (across (parentWrites 130 ++
      (pairWrites 261 ++ middle upperWrites 130)) 65) 131) ws 131 0x3ca650) :
    Built m s z v (pairWrites 262 ++ across (parentWrites 130 ++
      (pairWrites 261 ++ middle upperWrites 130)) 65) (ws ++ [addr 131 + 24]) 131 0x3ca650 :=
  child.prepend (other := [addr 131 + 24]) (w := pairWrites 262 ++ across (parentWrites 130 ++
      (pairWrites 261 ++ middle upperWrites 130)) 65) (cross131_bridge cross kept) le_rfl

#print axioms join131_prepend_cross
end Alias29.U2752.HT3.Launch.Group
