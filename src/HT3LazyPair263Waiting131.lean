import HT3LazyPair263Survives131

/-! Statement and proofs; built by the lead before landing.

The three reads pending at frame 131 are still valid after the pair of frame 263 has been built: the
pair writes of frame 263 are preserved by the built pair, and the reads survive them. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u v : MachineState} {w : List Word} {key : Word}

theorem pair263_waiting131 (pending : Waiting u 131 0x490a40 key)
    (pair : PairRun m h s u v w 263 0x4bcf00 0x4bd068 0x490de8) :
    Waiting v 131 0x490a40 key :=
  pending.move pair.toBuilt.preserved pair263_survives131

#print axioms pair263_waiting131
end Alias29.U2752.HT3.Launch.Group
