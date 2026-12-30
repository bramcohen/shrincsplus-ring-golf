import HT3LazyMiss32Room
import HT3LaunchDrain2752

/-! Statement and proofs; built by the lead before landing.

At a state whose words at the frame plus 4 and plus 8 of the installed frame 32 are the installed list
address and the installed limit, the unsigned comparison of the end against the limit holds. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {v : MachineState}

theorem miss32_room_at
    (finish : TopSeek.word v (addr 32) 4 = ((Frames.lists 32).truncate 32).zeroExtend 64)
    (limit : TopSeek.word v (addr 32) 8 =
      ((Frames.limit 32 (Frames.lists 32)).truncate 32).zeroExtend 64) :
    (TopSeek.word v (addr 32) 4).ult (TopSeek.word v (addr 32) 8) = true := by
  rw [finish,limit]
  exact Frames.room32

#print axioms miss32_room_at
end Alias29.U2752.HT3.Launch.Group
