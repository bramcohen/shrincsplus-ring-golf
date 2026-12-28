import HT3LazyMiss32Left
import HT3LazyComparedMissDown

/-! Statement and proofs; built by the lead before landing.

The installed frame 32 is a draw row at a live heap over the completed frame-65 history, given that
it is not the base frame and has room: both index bounds are decided and the left word is the frame
of its left child. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {s v : MachineState}

theorem miss32_row (fields : Frames.Fields 32 s)
    (live : LiveHeap s v (parentWrites 65 ++ (groupWrites 131 ++
      across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65)))
    (nonroot : Frames.addr 32 ≠ v.getReg .x6)
    (room : (TopSeek.word v (addr 32) 4).ult (TopSeek.word v (addr 32) 8) = true) :
    DrawRow v 32 :=
  ⟨by decide,by decide,nonroot,room,miss32_left fields live⟩

#print axioms miss32_row
end Alias29.U2752.HT3.Launch.Group
