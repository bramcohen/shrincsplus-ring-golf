import Uniform2754ChainLateProofDpConcrete

/-! The physical history has exactly the pool sizes and stale limits of the fold. -/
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

def lowerDate (j t : ℕ) := if t < startDate j then 0 else startDate j

def registers (coarse : Bool) (k : Fin 3) (x : Ticket) (y : Bucket n)
    (a : Schedule n j) (t flags : ℕ) (l d : List ℕ) : Hist :=
  ⟨(retained k x y a t).card,decide (1 < (restart k x y a t).card),
    (counted k x y a (if t ≤ startDate j then 0 else startDate j) t).card,flags,l,d,
    if t ≤ startDate j then 0 else traceBucket coarse k x y a (startDate j)⟩

def poolsAt (k : Fin 3) (x : Ticket) (y : Bucket n) (a : Schedule n j) (t : ℕ) :=
  poolSet (counted k x y a (lowerDate j t) t) (occupied k x y a t)

variable (coarse : Bool) (t flags : ℕ) (l d : List ℕ)

theorem register_pending :
    pendingSize (registers coarse k x y a t flags l d) = pCount k x y a t := by
  simp only [pendingSize,registers,pCount,decide_eq_true_eq]

theorem register_count (plan : admissibleStops k x y a r) :
    resetCount j t (registers coarse k x y a t flags l d) =
      (counted k x y a (lowerDate j t) t).card := by
  unfold resetCount
  rw [register_pending]
  rcases lt_trichotomy t (startDate j) with lt|eq|gt
  · simp [registers,lowerDate,lt,lt.le,lt.ne]
  · subst t
    rw [if_pos rfl,lowerDate,if_neg (lt_irrefl _),atReset]
    exact (occupied_size plan _).symm
  · simp [registers,lowerDate,gt.not_ge,gt.not_gt,gt.ne']

theorem register_bucket (lo : startDate j ≤ t) :
    resetBucket j t coarse (registers coarse k x y a t flags l d) =
      traceBucket coarse k x y a (startDate j) := by
  unfold resetBucket
  rw [register_pending]
  rcases lo.eq_or_lt with eq|gt
  · subst t
    simp only [registers,le_refl,if_true,traceBucket,bucketCode]
  · simp [registers,gt.ne',gt.not_ge]

theorem register_pools (plan : admissibleStops k x y a r) (hi : t ≤ j) :
    Pools j t (registers coarse k x y a t flags l d)
      (poolsAt k x y a t) (counted k x y a 0 t) coarse := by
  have size (u : ℕ) : (poolsAt k x y a t u).card =
      picks n j t (registers coarse k x y a t flags l d) u := by
    unfold picks poolsAt
    rw [register_count _ _ _ _ _ plan,register_pending,trace_slots plan]
    rfl
  refine ⟨size,?_,?_⟩
  · intro u e
    subst u
    by_cases early : t < startDate j
    · have off : Disjoint (poolsAt k x y a t 1) (counted k x y a 0 t) := by
        unfold poolsAt poolSet lowerDate
        rw [if_pos early,if_neg (by decide : ¬(1:ℕ) = 0)]
        exact disjoint_left.mpr fun _ m => (mem_sdiff.mp m).2
      exact ⟨by rw [disjoint_iff_inter_eq_empty.mp off,card_empty]; exact Nat.zero_le _,
        fun _ => off⟩
    · have lo := le_of_not_gt early
      refine ⟨?_,fun h => (early h).elim⟩
      rw [register_bucket _ _ _ _ _ lo,poolsAt,lowerDate,if_neg early]
      exact trace_stale plan lo hi coarse
  · intro u hu v hv i mem
    rw [←size]
    exact pool_erase _ _ hu hv mem

#print axioms register_count
#print axioms register_pools
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
