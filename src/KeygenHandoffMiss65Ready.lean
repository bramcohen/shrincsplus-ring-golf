import KeygenHandoffMiss65Row
import HT3LiveRowNonroot

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, the installed frame 65 is a draw row at a live heap over the completed
frame-131 history, with the non-root fact for frame 65 recovered from the handoff. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open HT3.Frames (addr)
set_option autoImplicit false
set_option maxRecDepth 16000

theorem Handoff0.miss65_ready {sk : SecretKey} {s v : MachineState} (a : Handoff0 sk s)
    (live : LiveHeap s v (HT3.Launch.Group.groupWrites 131 ++
      HT3.Launch.Group.across (HT3.Launch.Group.parentWrites 130 ++ (HT3.Launch.Group.pairWrites 261 ++
        HT3.Launch.Group.middle HT3.Launch.Group.upperWrites 130)) 65)) :
    HT3.Launch.Group.DrawRow v 65 :=
  a.miss65_row live (HT3.Launch.Group.live_row_nonroot (j := 65) (by decide) (by decide)
    ((live.regs .x6 (by decide)).trans a.branch_fields.ref))

#print axioms Handoff0.miss65_ready
end Alias29.U2752.KeygenPath
