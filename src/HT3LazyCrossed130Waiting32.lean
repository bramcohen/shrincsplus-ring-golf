import HT3LazyCross130Survives32
import HT3LaunchGroupSide2752

/-! Statement and proofs; built by the lead before landing.

The three reads pending at frame 32 survive the crossing of frame 130. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem Crossed.waiting32_of_130 {m : Mode} {h : Hash} {s u v : MachineState} {w : List Word}
    {l key : Word} (cross : Crossed m s u v w 130 l) (pending : Waiting u 32 0x321030 key) :
    Waiting v 32 0x321030 key :=
  pending.move (cross.preserves (by decide) 0x3c7ef0) cross130_survives32

#print axioms Crossed.waiting32_of_130
end Alias29.U2752.HT3.Launch.Group
