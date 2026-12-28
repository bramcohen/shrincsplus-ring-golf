import HT3LazyPreservesDescend
import HT3LaunchGroupFour2752
import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

After the crossing of frame 131, a kept descent through the later seek preserves the frame-131 step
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

theorem cross131_bridge
    (cross : Crossed m s z x (pairWrites 262 ++ across (parentWrites 130 ++
      (pairWrites 261 ++ middle upperWrites 130)) 65) 131 l)
    (kept : TopSeek.Kept x y) : Preserves z y [addr 131 + 24] 0x3ca650 :=
  (cross.preserves (by decide) 0x3ca650).descend kept

#print axioms cross131_bridge
end Alias29.U2752.HT3.Launch.Group
