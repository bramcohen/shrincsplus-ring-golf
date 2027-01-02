import SignLogCapWalkSeek2752

/-! Exact counts for row selection and parent reload from
SignLogCapPairReload2752. See LogCapOwnerMeter2752.md. -/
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

theorem paidSelect (pc : s.pc = loc l.seek 6) (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps image s (joinCost s) (joinCost s) t ∧ t.pc = loc l.seek (joinPC s) ∧
      Children s t := by
  obtain ⟨t,run,out⟩ := (seekSite l).shared.join pc span
  have bound : joinCost s ≤ 12 := by unfold joinCost; split_ifs <;> decide
  have check : OwnerWalk.test (seekBlocks l) 12 s.pc := by rw [pc]; cases l <;> decide +kernel
  exact ⟨t,(OwnerWalk.transfer (seekOld l) (seekNew l) check run bound).1,out⟩

theorem paidReload (pc : s.pc = loc l.seek 18)
    (child : Span (s.getReg .x4) 64) (par : Span (field s 20) 64)
    (sibling : Span (s.getReg .x4 ^^^ 64) 64) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = loc l.seek 24 ∧ Kept s t ∧
      t.getReg .x4 = field s 20 ∧ t.getReg .x9 = s.getReg .x4 ∧
      t.getReg .x8 = s.getReg .x4 ^^^ 64 ∧
      t.getReg .x13 = word s (field s 20) 24 ∧
      t.getReg .x14 = side (word s (field s 20) 24) ∧
      t.getReg .x16 = first s (s.getReg .x4 ^^^ 64) := by
  obtain ⟨t,run,out⟩ := (seekSite l).shared.resume pc child par sibling
  have check : OwnerWalk.test (seekBlocks l) 6 s.pc := by rw [pc]; cases l <;> decide +kernel
  exact ⟨t,(OwnerWalk.transfer (seekOld l) (seekNew l) check run le_rfl).1,out⟩

#print axioms paidSelect
#print axioms paidReload
end Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
