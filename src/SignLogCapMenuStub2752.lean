import SignLogCapMenuRun2752
import OwnerMenuCall2752

/-! See docs/reduction/SignLogCapChildMenu2752.md. Source ranges of the three tip stubs. -/
namespace Alias29.U2752.Signer.OwnerMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.TargetStages.Issue.Menu (Checked)
open OwnerTip (atPC)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

variable {s t : MachineState} {p : Word} {c : Nat}

theorem Site.cut0 (site : Site p) (q : Hash) (pc : s.pc = atPC p 0)
    (run : Steps image s 7 c t) : Prefix SignerLog.image q ownerStop s t 7 := by
  have ok : Checked (atPC p 0).toNat 7 := by
    rcases site with rfl | rfl | rfl <;> unfold Checked <;> decide +kernel
  exact ok.run q run (by rw [pc]) (by rw [pc])

theorem Site.cut7 (site : Site p) (q : Hash) (pc : s.pc = atPC p 7)
    (run : Steps image s 3 c t) : Prefix SignerLog.image q ownerStop s t 3 := by
  have ok : Checked (atPC p 7).toNat 3 := by
    rcases site with rfl | rfl | rfl <;> unfold Checked <;> decide +kernel
  exact ok.run q run (by rw [pc]) (by rw [pc])

theorem Site.cut10 (site : Site p) (q : Hash) (pc : s.pc = atPC p 10)
    (run : Steps image s 1 c t) : Prefix SignerLog.image q ownerStop s t 1 := by
  have ok : Checked (atPC p 10).toNat 1 := by
    rcases site with rfl | rfl | rfl <;> unfold Checked <;> decide +kernel
  exact ok.run q run (by rw [pc]) (by rw [pc])

theorem Site.cut11 (site : Site p) (q : Hash) (pc : s.pc = atPC p 11)
    (run : Steps image s 2 c t) : Prefix SignerLog.image q ownerStop s t 2 := by
  have ok : Checked (atPC p 11).toNat 2 := by
    rcases site with rfl | rfl | rfl <;> unfold Checked <;> decide +kernel
  exact ok.run q run (by rw [pc]) (by rw [pc])

theorem Site.cut13 (site : Site p) (q : Hash) (pc : s.pc = atPC p 13)
    (run : Steps image s 2 c t) : Prefix SignerLog.image q ownerStop s t 2 := by
  have ok : Checked (atPC p 13).toNat 2 := by
    rcases site with rfl | rfl | rfl <;> unfold Checked <;> decide +kernel
  exact ok.run q run (by rw [pc]) (by rw [pc])

theorem Site.cut15 (site : Site p) (q : Hash) (pc : s.pc = atPC p 15)
    (run : Steps image s 4 c t) : Prefix SignerLog.image q ownerStop s t 4 := by
  have ok : Checked (atPC p 15).toNat 4 := by
    rcases site with rfl | rfl | rfl <;> unfold Checked <;> decide +kernel
  exact ok.run q run (by rw [pc]) (by rw [pc])

theorem Site.cut19 (site : Site p) (q : Hash) (pc : s.pc = atPC p 19)
    (run : Steps image s 2 c t) : Prefix SignerLog.image q ownerStop s t 2 := by
  have ok : Checked (atPC p 19).toNat 2 := by
    rcases site with rfl | rfl | rfl <;> unfold Checked <;> decide +kernel
  exact ok.run q run (by rw [pc]) (by rw [pc])

theorem Site.cut21 (site : Site p) (q : Hash) (pc : s.pc = atPC p 21)
    (run : Steps image s 3 c t) : Prefix SignerLog.image q ownerStop s t 3 := by
  have ok : Checked (atPC p 21).toNat 3 := by
    rcases site with rfl | rfl | rfl <;> unfold Checked <;> decide +kernel
  exact ok.run q run (by rw [pc]) (by rw [pc])

theorem Site.cut24 (site : Site p) (q : Hash) (pc : s.pc = atPC p 24)
    (run : Steps image s 1 c t) : Prefix SignerLog.image q ownerStop s t 1 := by
  have ok : Checked (atPC p 24).toNat 1 := by
    rcases site with rfl | rfl | rfl <;> unfold Checked <;> decide +kernel
  exact ok.run q run (by rw [pc]) (by rw [pc])

end Alias29.U2752.Signer.OwnerMenu
