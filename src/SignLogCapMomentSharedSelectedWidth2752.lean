import SignLogCapMomentFreshConcrete2752
import Uniform2752PhysJob

/-! A successful physical selection determines the exact Owner width.
See docs/reduction/SharedReachedOwnerStage2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open Uniform2752.Digest (Mark Place)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem shared_selected_width {D : Finset Query} (s : Submission) (sk : SecretKey)
    (tree : Sample D → MachineState) (mark : Sample D → Mark)
    (i : ℕ) (x : Sample D) (p : Place)
    (selected : Uniform2752.GiveUp.Phys.selectPhys (mark x)
      (fsAt s sk tree mark i x) (scanReply s sk i x) = some p) :
    widthAt s sk tree mark i x = Uniform2754.Calls.Digest.width p := by
  obtain ⟨pick, notExcluded⟩ := Uniform2752.GiveUp.Phys.selectPhys_some selected
  unfold widthAt physKind Uniform2752.PhysSelect.kind
  rw [pick]
  unfold Uniform2752.PhysSelect.kindOf
  rw [if_neg notExcluded]
  cases Uniform2752.PhysSelect.stratum (fsAt s sk tree mark i x) p <;> rfl

#print axioms shared_selected_width
end Alias29.U2752.LogCap.Price
