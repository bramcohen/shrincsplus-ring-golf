import Uniform2754ChainLateProofDpWeightPair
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

theorem weight_add (t : ℕ) (S : Finset (Fin n)) {i : Fin n} (off : i ∉ S) :
    dayWeight k x y z t * (∏ l ∈ S, debitAt k x y z t l) * debitAt k x y z t i ≤
      daily k x y z t := by
  rw [mul_assoc,mul_comm (∏ l ∈ S, _),←prod_insert off]
  exact weight_daily _ _

theorem daily_pair_one (d : Fin (j+1)) (center : ∀ i ∈ (z d).1, together k x (y i) d.val)
    (q : Bool → Fin n) (a : Bool) (ne : q a ≠ q (!a))
    (i : Fin n) (off : i ∉ ({q a,q (!a)} : Finset _))
    (both : (z d).2 = insert i {q a,q (!a)})
    (fees : ∀ b, rawFactor k x (y (q b)) j (d.val+1) =
      (releaseFee (pairGap a a b (Event.turn x d.val) (Event.turn (y (q b)) d.val)).natAbs : ℚ)) :
    daily k x y z d.val ≤ (paidPair a (rebateAt k x y z d) (Event.turn x d.val)
      (Event.turn (y (q a)) d.val) (Event.turn (y (q (!a))) d.val) : ℚ) *
        rawFactor k x (y i) j (d.val+1) := by
  have extra : 1 < rawFactor k x (y (q (!a))) j (d.val+1) := by
    rw [fees]
    exact outer_extra a _ _
  have diff : (z d).2 \ {q a,q (!a)} = {i} := by
    ext l
    rw [both,mem_sdiff,mem_insert,mem_singleton]
    exact ⟨fun h => h.1.resolve_right h.2,fun e => ⟨.inl e,by rwa [e]⟩⟩
  refine (restart_pair d center ne (by simp [both]) (by simp [both]) extra).trans_eq ?_
  simp only [diff,prod_singleton,fees,paidPair,innerGap,outerGap,Nat.cast_mul]
  split <;> simp

#print axioms weight_add
#print axioms daily_pair_one
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
