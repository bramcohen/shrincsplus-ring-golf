import Uniform2754ChainLateProofDpSchedule
import Uniform2754ChainLateProofDpEvaluate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}
open CensusDp

def outputAt (coarse : Bool) (k : Fin 3) (x : Ticket) (y : Bucket n)
    (a : Schedule n j) (t : ℕ) : Output :=
  let next := stateAt coarse k x y a (t+1)
  ⟨next.live,next.pending,next.count,next.flags,
    testCode (retained k x y a t) (retained k x y a (t+1)) (eligibility k x y a t)⟩

theorem evaluate_schedule (plan : admissibleStops k x y a r) {t : ℕ} (ht : t < j)
    (coarse : Bool) {price : List ℕ → List ℕ → ℕ → Bool → ℚ}
    (hp : Prices j (eligibility k x y a) price) (cont : Hist → ℚ) :
    let A := eligibility k x y a
    let C := retained k x y a t
    let V := retained k x y a (t+1)
    evaluateSet j t coarse price cont (stateAt coarse k x y a t)
        A C (C ∩ V) (outputAt coarse k x y a t) =
      closeCost j A t * cont (stateAt coarse k x y a (t+1)) := by
  have valid : ∀ u < t, ∀ i ∈ eligibility k x y a u, reached k x (y i) a i (u+1) :=
    fun _ h => eligible_seen (lt_trans h ht)
  dsimp only
  rw [evaluate_next ht hp _ _ _ _ inter_subset_left (tracked_survivors plan t valid)
    (eligible_update plan ht.le) rfl,←state_bucket]
  rfl

#print axioms evaluate_schedule
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
