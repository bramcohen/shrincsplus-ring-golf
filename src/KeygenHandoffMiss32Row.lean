import KeygenHandoffFrame
import KeygenHandoffBranchFields
import HT3LazyMiss32Row
import HT3LazyMiss32Nonroot

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, the installed frame 32 is a draw row at a live heap over the completed
frame-65 history, given only the unsigned room comparison: the frame fields and the nonroot fact are
recovered from the handoff. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open HT3.Frames (addr)
set_option autoImplicit false
set_option maxRecDepth 16000

theorem Handoff0.miss32_row {sk : SecretKey} {s v : MachineState} (a : Handoff0 sk s)
    (live : LiveHeap s v (HT3.Launch.Group.parentWrites 65 ++ (HT3.Launch.Group.groupWrites 131 ++
      HT3.Launch.Group.across (HT3.Launch.Group.parentWrites 130 ++ (HT3.Launch.Group.pairWrites 261 ++
        HT3.Launch.Group.middle HT3.Launch.Group.upperWrites 130)) 65)))
    (room : (TopSeek.word v (addr 32) 4).ult (TopSeek.word v (addr 32) 8) = true) :
    HT3.Launch.Group.DrawRow v 32 :=
  HT3.Launch.Group.miss32_row (a.frameFields 32 (by decide) (by decide) (by decide) (by decide))
    live (HT3.Launch.Group.miss32_nonroot a.branch_fields live) room

#print axioms Handoff0.miss32_row
end Alias29.U2752.KeygenPath
