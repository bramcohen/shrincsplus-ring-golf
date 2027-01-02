import SignLogCapChildHeaderExit2752
import SignLogCapOwnerStart2752
import SignLogOwnerGate2752

/-! See docs/reduction/SignLogRingComparison2752.md, "Capped owner installation",
and SignLogAtRequest2752.md on the initial slot count.
The private row induction from SignLogOwnerTreeStart2752 is repeated
to retain RowsTrace. Steps.det identifies its exit with install. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.DebitReadback
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {s t : MachineState} {h : Height}

theorem installedCount (pc : s.pc = h.entry)
    (exitRun : Steps SignerLog.image s (h.cost+390) (h.cost+390) t) :
    LogCap.OwnerPass.slots t = 1150000 := by
  obtain ⟨w,g,_,keep⟩ := Readback.install_replay pc exitRun
  change (extractWord32 (t.getMem 0x100010) 0).toNat = _
  rw [keep _ (by unfold Beyond; decide),g.mem _ (by decide)]
  change (extractWord32 (replaceWord32 (s.getMem 0x100010) 0 1150000) 0).toNat = _
  rw [(WordMem.extractWord32_replaceWord32_same _ _).1]
  rfl

open Alias29.U2752.LogCap.OwnerStart (Installation)

theorem credit (run : Installation h t) : LogCap.OwnerPass.slots t = 1150000 := by
  obtain ⟨_,pc,_,_,_,_,steps⟩ := run
  exact installedCount pc steps

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.DebitReadback
