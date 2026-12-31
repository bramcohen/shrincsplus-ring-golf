import SignLogOwnerRefusal2752
import SignLogOwnerJumpCode2752
import SignLogRetryTrace2752

/-! Express each owner retry cut as a prefix ending at the log
handler. The remaining 45 steps belong to the retry itself. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.OwnerPath (Height resume)
open Refusal (Row returned)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {s : MachineState} {f : Stage} {k : ℕ}

private theorem owner_height (r : Row) (owner : failedStage r = .owner) :
    ∃ l : Height, r.caller = resume l := by
  cases r with
  | owner4 => exact ⟨.h4,rfl⟩
  | owner5 => exact ⟨.h5,rfl⟩
  | owner6 => exact ⟨.h6,rfl⟩
  | ht0 | ht1 | ht2 => contradiction

theorem owner_cut (h : Hash) (cut : RetryCut s f k) (owner : f = .owner) :
    ∃ t, Prefix image h ownerStop s t (k-45) ∧ t.pc = 0x8ce8 ∧
      t.getReg .x2 = s.getReg .x2 ∧ LowerFrame s t := by
  cases cut with
  | handler stage pc =>
    rw [owner] at pc
    exact ⟨s,Prefix.refl,pc,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  | zero r pc zero =>
    obtain ⟨l,same⟩ := owner_height r owner
    exact ⟨missed s,miss miss_code branch_code l s h (pc.trans same) zero,
      rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  | refused r pc four base link =>
    obtain ⟨l,same⟩ := owner_height r owner
    have start := refusal_return (h := h) r pc four base link
    have last := miss miss_code branch_code l (returned r s) h same rfl
    exact ⟨missed (returned r s),start.trans last,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

#print axioms owner_height
#print axioms owner_cut
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
