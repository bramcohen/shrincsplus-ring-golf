import KeygenHandoffFrame
import KeygenHandoffBranchFields
import HT3LazyMiss65Row
import HT3LazyMiss65RoomAt

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, the installed frame 65 is a draw row at a live heap over the completed
frame-131 history, given only that frame 65 is not the root frame: the frame fields and the room
comparison are recovered from the handoff. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open HT3.Frames (addr)
set_option autoImplicit false
set_option maxRecDepth 16000

theorem Handoff0.miss65_row {sk : SecretKey} {s v : MachineState} (a : Handoff0 sk s)
    (live : LiveHeap s v (HT3.Launch.Group.groupWrites 131 ++
      HT3.Launch.Group.across (HT3.Launch.Group.parentWrites 130 ++ (HT3.Launch.Group.pairWrites 261 ++
        HT3.Launch.Group.middle HT3.Launch.Group.upperWrites 130)) 65))
    (nonroot : addr 65 ≠ v.getReg .x6) :
    HT3.Launch.Group.DrawRow v 65 :=
  let fields := a.frameFields 65 (by decide) (by decide) (by decide) (by decide)
  HT3.Launch.Group.miss65_row fields live nonroot (HT3.Launch.Group.miss65_room_at fields live)

#print axioms Handoff0.miss65_row
end Alias29.U2752.KeygenPath
