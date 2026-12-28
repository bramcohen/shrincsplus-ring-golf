import HT3LazyMiss65Finish
import HT3LazyMiss65LimitRead

/-! Statement and proofs; built by the lead before landing.

At a live heap over the completed frame-131 history, the unsigned comparison of the end word of the
installed frame 65 against its limit word holds, by reading both words and the installed comparison
of the truncated, zero-extended list address and limit. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {s v : MachineState}

theorem miss65_room_at (fields : Frames.Fields 65 s)
    (live : LiveHeap s v (groupWrites 131 ++
      across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65)) :
    (TopSeek.word v (addr 65) 4).ult (TopSeek.word v (addr 65) 8) = true := by
  have room : (((Frames.lists 65).truncate 32).zeroExtend 64).ult
      (((Frames.limit 65 (Frames.lists 65)).truncate 32).zeroExtend 64) = true := by
    decide +kernel
  rw [miss65_finish fields live,miss65_limit_read fields live]
  exact room

#print axioms miss65_room_at
end Alias29.U2752.HT3.Launch.Group
