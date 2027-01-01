import SignLogCapWalkLeg2752
import SignLogCapMenuPath2752

/-! Transfer MenuChain paths with both charges using the checked
chain region. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open SignerLog.Scan.TargetStages.Issue
open SignerLog.Scan.TargetStages.Issue.Menu.Chain

variable {s t : MachineState} {n b c : Nat} {q : Hash}

theorem chain_steps (run : Steps Signer.image s n c t) (limit : n ≤ rank s.pc) :
    Steps image s n c t := by
  induction run with
  | refl => exact .refl _
  | @step s u t i k d op step _ ih =>
    obtain ⟨same,bound⟩ := ordinary (by omega) op step
    exact .step same step (ih (by omega))

theorem chain_path (path : Signer.MenuChain.Path q s n b c t)
    (limit : n ≤ rank s.pc) : Leg q s t b c := by
  induction path with
  | steps run => exact .steps q (chain_steps run limit)
  | request op mode valid one =>
    exact .request q (SignerLog.Direct.fetched region_ok (inside limit) op).1 mode valid one
  | trans first last ih jh =>
    have h := (by_path first (by omega)).2
    exact (ih (by omega)).trans (jh (by omega))

#print axioms chain_steps
#print axioms chain_path
end Alias29.U2752.LogCap.OwnerWalk
