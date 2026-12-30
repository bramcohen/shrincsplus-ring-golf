import HT3LazyJoin130Survives32
import HT3LaunchGroupTip2752

/-! Statement and proofs; built by the lead before landing.

The three reads pending at frame 32 survive the built node of frame 130. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem Built.waiting32_of_130 {m : Mode} {s u v : MachineState} {w : List Word} {key : Word}
    (built : Built m s u v w (parentWrites 130) 130 0x3c7ef0)
    (pending : Waiting u 32 0x321030 key) : Waiting v 32 0x321030 key :=
  pending.move built.preserved join130_survives32

#print axioms Built.waiting32_of_130
end Alias29.U2752.HT3.Launch.Group
