import HT3LazyCross130Bridge

/-! Statement and proofs; built by the lead before landing.

A completed node at frame 130 that starts after the kept descent from the crossing of frame 130
extends back across the crossing and the descent: they change only the step word of frame 130, which
joins the preserved writes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {s x y z v : MachineState} {l : Word} {ws : List Word}

theorem join130_prepend_cross (cross : Crossed m s z x (pairWrites 260 ++ upperWrites) 130 l)
    (kept : TopSeek.Kept x y)
    (child : Built m s y v (middle upperWrites 130) ws 130 l) :
    Built m s z v (pairWrites 260 ++ upperWrites) (ws ++ [addr 130 + 24]) 130 l :=
  child.prepend (other := [addr 130 + 24]) (w := pairWrites 260 ++ upperWrites)
    ((cross.preserves (by decide) l).descend kept) le_rfl

#print axioms join130_prepend_cross
end Alias29.U2752.HT3.Launch.Group
