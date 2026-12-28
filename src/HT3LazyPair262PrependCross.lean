import HT3LaunchGroupPair2752
import HT3LazyCross130Bridge

/-! Statement and proofs; built by the lead before landing.

A completed node at frame 262 that starts after the crossing of frame 262 extends back across it,
adding the step word of frame 262 to the preserved writes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {s t u z : MachineState} {d l : Word} {w : List Word}

theorem pair262_prepend_cross
    (cross : Crossed m s t u (addr 524 :: w) 262 l)
    (child : Built m s u z (rightWrites w 262)
      (parentWrites 262 ++ [addr 525]) 262 d) :
    Built m s t z (addr 524 :: w)
      ((parentWrites 262 ++ [addr 525]) ++ [addr 262 + 24]) 262 d :=
  child.prepend (other := [addr 262 + 24]) (w := addr 524 :: w)
    (cross.preserves (by decide) d) le_rfl

#print axioms pair262_prepend_cross
end Alias29.U2752.HT3.Launch.Group
