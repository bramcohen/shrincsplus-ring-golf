import SignLogTreeReports2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.Signer.Scan
open Attached (revealSteps advanceCost)
open Attached.Route (Ring)
open Uniform2752.Digest (Place)
open Issue (Prefix Endpoint ownerStop haltRun)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def OwnerChoice (h : Hash) (v s : MachineState) (r : Salt) (a : BitVec 256)
    (p : Place) (target cap : ℕ) : Prop :=
  let result := (evalWithAnswerFn h (owner v r a p target)).2
  (result = some () → ∃ u i, Prefix image h ownerStop s u i ∧
    Endpoint image ownerStop u ∧ issued u = true ∧ i ≤ cap) ∧
  (result = none → ∃ u i, Prefix image h ownerStop s u i ∧ Miss s u .owner i cap)

variable {h : Hash} {v w old decoded : MachineState} {p : Place} {r : Salt}
    {a : BitVec 256} {n k b cap target : ℕ}

theorem After.choice (prev : After h old decoded p n k .ht0 target w)
    (build : ∀ s, Ring retryExtra old decoded p n k s → readTarget s = target →
      OwnerChoice h v s r a p target cap)
    (room : revealSteps .ht0 + advanceCost .ht0 + cap ≤ b) (small : b ≤ CYCLE_LIMIT) :
    ((evalWithAnswerFn h (owner v r a p target)).2 = some () → Succeeds image h w (b+1)) ∧
    ((evalWithAnswerFn h (owner v r a p target)).2 = none →
      Miss w (haltRun h w).1 .owner (haltRun h w).2.steps b) := by
  obtain ⟨_,s,path,fr,ring,eq⟩ := prev
  obtain ⟨pass,fail⟩ := build s ring eq
  constructor
  · intro yes
    obtain ⟨u,i,run,done,ok,cost⟩ := pass yes
    have bound : revealSteps .ht0 + advanceCost .ht0 + i ≤ b := by omega
    obtain ⟨state,steps⟩ := Issue.owner_result (path.trans run) done (bound.trans small)
    apply (Issue.halt_link h w).success (b := 1)
    · rw [state]
      exact Issue.succeeds ok
    · rw [steps]
      omega
  · intro no
    obtain ⟨u,i,run,miss⟩ := fail no
    exact owner_miss (path.trans run)
      ⟨miss.pc,miss.stack,fr.trans miss.frame,le_trans (Nat.add_le_add le_rfl miss.cost) room⟩ small

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
