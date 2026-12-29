import SignLogOwnerPaths2752
import SignLogCompareReport2752

/-! Consume the last reveal prefix and supply both owner obligations
of Retry.both. The caller supplies the cap and image layout. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.Signer.Scan.Attached (revealSteps advanceCost)
open Alias29.U2752.Signer.Scan.Attached.Route (Ring)
open Uniform2752.Digest (Place)
open Issue (Finish haltRun packedState)
open Issue.Opening (Layout TailCode packed_fetch)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {h : Hash} {s v old decoded : MachineState} {p : Place} {r : Salt}
    {a : BitVec 256} {target b cap n k : ℕ}

theorem OwnerPaths.last
    (paths : OwnerPaths image h s (ownerStart v r a p target) b)
    (shared : Layout image) (tail : TailCode image) (small : b ≤ CYCLE_LIMIT) :
    (Finish (haltRun h s).1 (haltRun h (ownerStart v r a p target)).1 ∧
      (haltRun h s).2.steps ≤ b) ∧
    ((evalWithAnswerFn h (owner v r a p target)).2 = none →
      Miss s (haltRun h s).1 .owner (haltRun h s).2.steps b) := by
  obtain ⟨same,result⟩ := paths.result shared tail small
  refine ⟨same,?_⟩
  intro no
  rcases result with ⟨z,eq⟩ | miss
  · have pc : (haltRun h (ownerStart v r a p target)).1 = packedState z := eq
    unfold owner at no
    rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure] at no
    change (if issued (haltRun h (ownerStart v r a p target)).1 then some () else none) =
      none at no
    rw [pc,issued,packed_fetch tail z] at no
    exact absurd no (by change ¬ (some () = (none : Option Unit)); decide)
  · exact miss

theorem After.owner (near : After h old decoded p n k .ht0 target s)
    (paths : ∀ w, Ring retryExtra old decoded p n k w → readTarget w = target →
      OwnerPaths image h w (ownerStart v r a p target) cap)
    (shared : Layout image) (tail : TailCode image)
    (cost : revealSteps .ht0 + advanceCost .ht0 + cap ≤ b) (small : b ≤ CYCLE_LIMIT) :
    (Finish (haltRun h s).1 (haltRun h (ownerStart v r a p target)).1 ∧
      (haltRun h s).2.steps ≤ b) ∧
    ((evalWithAnswerFn h (owner v r a p target)).2 = none →
      Miss s (haltRun h s).1 .owner (haltRun h s).2.steps b) := by
  obtain ⟨_,w,pre,fr,ring,eq⟩ := near
  exact ((paths w ring eq).prepend pre fr cost).last shared tail small

#print axioms OwnerPaths.last
#print axioms After.owner
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
