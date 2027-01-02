import SignLogCapPairCompare2752

/-! Count partner tests with the installed-image Steps from transfer.
See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open TargetStages.Issue (Prefix TracePrefix ownerStop)
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open TopSeek
variable {l : Tree} {s t u : MachineState} {n : Nat}

private theorem paidChecked39 (l : Tree) : OwnerWalk.test (partnerBlocks l) 4 (loc l.seek 39) := by
  cases l <;> decide +kernel

theorem paidCompare (pc : s.pc = loc l.seek 39)
    (more : (s.getReg .x16).ult (s.getReg .x22) = true) (valid : Span (s.getReg .x16) 32) :
    ∃ t, Steps image s 4 4 t ∧
      t.pc = loc l.seek (if s.getReg .x21 != label s (s.getReg .x16) then 39 else 43) ∧
      Cursor s t ∧ t.getReg .x16 = s.getReg .x16 + 32 := by
  obtain ⟨t,run,next,out⟩ := (seekSite l).shared.compare pc more valid
  have check : OwnerWalk.test (partnerBlocks l) 4 s.pc := by rw [pc]; exact paidChecked39 l
  exact ⟨t,(OwnerWalk.transfer (partnerOld l) (partnerNew l) check run le_rfl).1,next,out⟩

theorem paidExhaust (pc : s.pc = loc l.seek 39) (stop : past s = true) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = loc l.seek 51 ∧ Cursor s t := by
  obtain ⟨t,run,out⟩ := (seekSite l).shared.exhaust pc stop
  have check : OwnerWalk.test (partnerBlocks l) 4 s.pc := by rw [pc]; exact paidChecked39 l
  exact ⟨t,(OwnerWalk.transfer (partnerOld l) (partnerNew l) check run (by decide)).1,out⟩

theorem paidAdvance (pc : s.pc = loc l.seek 51) (valid : Span (s.getReg .x4) 64) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = l.seek ∧ Write s t (incWord s) ∧
      t.getReg .x13 = s.getReg .x13 + 1 := by
  obtain ⟨t,run,out⟩ := (seekSite l).shared.advance pc valid
  have check : OwnerWalk.test (partnerBlocks l) 4 s.pc := by rw [pc]; cases l <;> decide +kernel
  exact ⟨t,(OwnerWalk.transfer (partnerOld l) (partnerNew l) check run le_rfl).1,out⟩

theorem paidChoosePair (pc : s.pc = loc l.seek 43) (valid : Span (s.getReg .x4) 64) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = loc l.seek 90 ∧ Write s t (savedWord s) ∧
      t.getReg .x17 = (if s.getReg .x14 != 0 then s.getReg .x16 - 32 else s.getReg .x20) ∧
      t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else s.getReg .x16 - 32) := by
  obtain ⟨t,run,out⟩ := (seekSite l).matched pc valid
  have check : OwnerWalk.test (partnerBlocks l) 5 s.pc := by rw [pc]; cases l <;> decide +kernel
  exact ⟨t,(OwnerWalk.transfer (partnerOld l) (partnerNew l) check run le_rfl).1,out⟩

#print axioms paidCompare
#print axioms paidExhaust
#print axioms paidAdvance
#print axioms paidChoosePair
end Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
