import HT3LazyPreservesDescend
import HT3LaunchGroupFour2752
import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

After the crossing of frame 65, a kept descent through the later seek preserves the frame-65 step
word: the preserved history extends to the target configuration. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek (code)
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {s x y z : MachineState} {l : Word}

theorem cross65_bridge
    (cross : Crossed m s z x (parentWrites 130 ++
      (pairWrites 261 ++ middle upperWrites 130)) 65 l)
    (kept : TopSeek.Kept x y) : Preserves z y [addr 65 + 24] 0x3238b0 :=
  (cross.preserves (by decide) 0x3238b0).descend kept

#print axioms cross65_bridge
end Alias29.U2752.HT3.Launch.Group
