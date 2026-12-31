import SignLogTreeReports2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.Signer.Scan
open Attached (revealSteps advanceCost)
open Attached.Route (Ring)
open Uniform2752.Digest (Place)
open Issue (Prefix Endpoint ownerStop haltRun Finish)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def OwnerReport (h : Hash) (v s : MachineState) (r : Salt) (a : BitVec 256)
    (p : Place) (target cap : ℕ) : Prop :=
  ∃ u i, Prefix image h ownerStop s u i ∧ Endpoint image ownerStop u ∧ i ≤ cap ∧
    Finish u (haltRun h (ownerStart v r a p target)).1 ∧
    ((evalWithAnswerFn h (owner v r a p target)).2 = none → Miss s u .owner i cap)

variable {h : Hash} {v w old decoded : MachineState} {p : Place} {r : Salt}
    {a : BitVec 256} {n k b cap target : ℕ}

theorem After.owner_pair (prev : After h old decoded p n k .ht0 target w)
    (build : ∀ s, Ring retryExtra old decoded p n k s → readTarget s = target →
      OwnerReport h v s r a p target cap)
    (room : revealSteps .ht0 + advanceCost .ht0 + cap ≤ b) (small : b ≤ CYCLE_LIMIT) :
    (Finish (haltRun h w).1 (haltRun h (ownerStart v r a p target)).1 ∧
      (haltRun h w).2.steps ≤ b) ∧
    ((evalWithAnswerFn h (owner v r a p target)).2 = none →
      Miss w (haltRun h w).1 .owner (haltRun h w).2.steps b) := by
  obtain ⟨_,s,path,fr,ring,eq⟩ := prev
  obtain ⟨u,i,run,done,cost,same,fail⟩ := build s ring eq
  have bound : revealSteps .ht0 + advanceCost .ht0 + i ≤ b := by omega
  obtain ⟨state,steps⟩ := Issue.owner_result (path.trans run) done (bound.trans small)
  rw [state,steps]
  refine ⟨⟨same,bound⟩,?_⟩
  intro no
  have m := fail no
  exact ⟨m.pc,m.stack,fr.trans m.frame,bound⟩

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
