import HT3LazyTip523Survives261

/-! Statement and proofs; built by the lead before landing.

The three reads pending at frame 261 are still valid after the tip of frame 523 has been built: the
store of frame 523 is preserved by the built tip, and the reads survive them. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u v : MachineState} {w : List Word} {key : Word}

theorem tip523_waiting261 (pending : Waiting u 261 0x4bc960 key)
    (tip : Tip m h s u v w 523 0x4bcac8) :
    Waiting v 261 0x4bc960 key :=
  pending.move tip.preserved tip523_survives261

#print axioms tip523_waiting261
end Alias29.U2752.HT3.Launch.Group
