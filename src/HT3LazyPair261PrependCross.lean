import HT3LaunchGroupPair2752
import HT3LazyCross130Bridge

/-! Statement and proofs; built by the lead before landing.

A completed node at frame 261 that starts after the crossing of frame 261 extends back across it,
adding the step word of frame 261 to the preserved writes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {s t u z : MachineState} {d : Word}

theorem pair261_prepend_cross
    (cross : Crossed m s t u (addr 522 :: middle upperWrites 130) 261 0x4bc960)
    (child : Built m s u z (rightWrites (middle upperWrites 130) 261)
      (parentWrites 261 ++ [addr 523]) 261 d) :
    Built m s t z (addr 522 :: middle upperWrites 130)
      ((parentWrites 261 ++ [addr 523]) ++ [addr 261 + 24]) 261 d :=
  child.prepend (other := [addr 261 + 24]) (w := addr 522 :: middle upperWrites 130)
    (cross.preserves (by decide) d) le_rfl

#print axioms pair261_prepend_cross
end Alias29.U2752.HT3.Launch.Group
