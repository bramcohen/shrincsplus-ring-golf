import Uniform2754ChainLateProofDpRestart

/-! Rebate the outer lane of a pending pair, or a lone far pass. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {p : Profile} {x : Ticket} {y : Bucket n} {z : Trace n j}

variable (d : Fin (j+1))
open CensusDp

def rebateAt (k : Fin 3) (x : Ticket) (y : Bucket n) (z : Trace n j) (d : Fin (j+1)) :=
  rebated j (CensusDp.base j) d.val (flagsAt k x y z d.val)

theorem restart_waive {i : Fin n} (mem : i ∈ (z d).2)
    (extra : 1 < rawFactor k x (y i) j (d.val+1)) (r : rebateAt k x y z d) :
    mayWaive k x y z i d.val :=
  ⟨Nat.le_of_lt_succ d.isLt,r,by rw [seen]; exact ⟨d.isLt,mem_union.mpr (.inr mem)⟩,extra⟩

theorem restart_one (center : ∀ i ∈ (z d).1, together k x (y i) d.val)
    {i : Fin n} (eq : (z d).2 = {i}) :
    daily k x y z d.val ≤
      if rebateAt k x y z d then 1 else rawFactor k x (y i) j (d.val+1) := by
  have full := restart_full d center
  rw [eq,prod_singleton] at full
  split
  next r =>
    by_cases h : 1 < rawFactor k x (y i) j (d.val+1)
    · have b := restart_skip d center (restart_waive d (by simp [eq]) h r)
      simpa [eq] using b
    · exact full.trans (le_of_not_gt h)
  next => exact full

theorem restart_pair (center : ∀ i ∈ (z d).1, together k x (y i) d.val)
    {i q : Fin n} (ne : i ≠ q) (mi : i ∈ (z d).2) (mq : q ∈ (z d).2)
    (extra : 1 < rawFactor k x (y q) j (d.val+1)) :
    let f := fun l => rawFactor k x (y l) j (d.val+1)
    daily k x y z d.val ≤ f i * (if rebateAt k x y z d then 1 else f q) *
      ∏ l ∈ (z d).2 \ {i,q}, f l := by
  let f := fun l => rawFactor k x (y l) j (d.val+1)
  have eq : (z d).2 \ {i,q} = ((z d).2.erase q).erase i := by
    ext l
    simp [and_assoc,and_comm]
  have m := mem_erase.mpr ⟨ne,mi⟩
  have id := prod_erase_mul ((z d).2.erase q) f m
  dsimp only
  rw [eq]
  split
  next r =>
    have e := restart_skip d center (restart_waive d mq extra r)
    refine e.trans (le_of_eq ?_)
    change (∏ l ∈ (z d).2.erase q, f l) = f i * 1 * ∏ l ∈ ((z d).2.erase q).erase i, f l
    rw [mul_one,mul_comm,id]
  next =>
    refine (restart_full d center).trans (le_of_eq ?_)
    change (∏ l ∈ (z d).2, f l) = f i * f q * ∏ l ∈ ((z d).2.erase q).erase i, f l
    rw [←prod_erase_mul _ f mq,←id]
    ac_rfl

#print axioms restart_one
#print axioms restart_pair
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
