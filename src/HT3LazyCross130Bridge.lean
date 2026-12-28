import HT3LazyPreservesDescend
import HT3LazyDown261Left

/-! Statement and proofs; built by the lead before landing.

After the crossing of frame 130, a kept descent through the later seek preserves the frame-130 step word:
the preserved history extends to the target configuration. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek (code)
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {s x y z : MachineState} {l : Nat}

theorem cross130_bridge (cross : Crossed m s z x (pairWrites 260 ++ upperWrites) 130 l)
    (kept : TopSeek.Kept x y) : Preserves z y [addr 130 + 24] 0x3c7ef0 :=
  (cross.preserves (by decide) 0x3c7ef0).descend kept

#print axioms cross130_bridge
end Alias29.U2752.HT3.Launch.Group
