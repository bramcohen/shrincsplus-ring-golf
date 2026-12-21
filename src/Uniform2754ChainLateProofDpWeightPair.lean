import Uniform2754ChainLateProofDpWeight
import Uniform2754ChainLateProofDpPay
import Uniform2754ChainLateProofPendingFee
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {z : Trace n j}

theorem outer_extra (a c e : Bool) : (1:ℚ) < releaseFee (outerGap a c e).natAbs := by
  cases a <;> cases c <;> cases e <;> norm_num [outerGap,pairGap,shift,releaseFee]

theorem weight_pair (d : Fin (j+1)) (center : ∀ i ∈ (z d).1, together k x (y i) d.val)
    (q : Bool → Fin n) (a : Bool) (ne : q a ≠ q (!a))
    (both : (z d).2 = {q a,q (!a)})
    (fees : ∀ b, rawFactor k x (y (q b)) j (d.val+1) =
      (releaseFee (pairGap a a b (Event.turn x d.val) (Event.turn (y (q b)) d.val)).natAbs : ℚ)) :
    ∀ S : Finset (Fin n), dayWeight k x y z d.val * (∏ i ∈ S, debitAt k x y z d.val i) ≤
      paidPair a (rebateAt k x y z d) (Event.turn x d.val)
        (Event.turn (y (q a)) d.val) (Event.turn (y (q (!a))) d.val) := by
  intro S
  have extra : 1 < rawFactor k x (y (q (!a))) j (d.val+1) := by
    rw [fees]
    exact outer_extra a _ _
  have pay := restart_pair d center ne (by simp [both]) (by simp [both]) extra
  refine (weight_daily _ S).trans (pay.trans (le_of_eq ?_))
  simp only [both,sdiff_self,prod_empty,mul_one,fees,paidPair,innerGap,outerGap,Nat.cast_mul]
  split <;> simp

theorem pair_fees (hj : j < 44) (u : Ranks (Fin n)) (a : Schedule n j)
    {r : Fin n → ℕ} (plan : admissibleStops k (rerank k x u.2) (rerankBucket k y u) a r)
    (d : Fin j) (q : Bool → Fin n) (pair : a d = .inr q) (b : Bool) :
    rawFactor k x (y (q b)) j (d.val+2) =
      (releaseFee (pairGap (Event.turn x d.val) (Event.turn x d.val) b
        (Event.turn x (d.val+1)) (Event.turn (y (q b)) (d.val+1))).natAbs : ℚ) := by
  have obs := plan.1 d
  rw [pair,positiveAt] at obs
  have h := pendingFee j (obs b).1 (obs b).2
  have same (v : Ticket) (r : Vector11) (t : ℕ) (ht : t < 44) :
      Event.turn (rerank k v r) t = Event.turn v t := swapDir _ _ _ _ ht
  simpa only [rerankBucket,swapFactor _ _ _ _ _ _ hj (by omega : d.val+2 ≤ j+1),
    same _ _ d.val (by omega),same _ _ (d.val+1) (by omega)] using h

#print axioms weight_pair
#print axioms pair_fees
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
