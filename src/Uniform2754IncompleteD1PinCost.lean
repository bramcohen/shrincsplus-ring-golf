import Uniform2754LatePrefixCore
import Uniform2754IncompleteD1PoolPrice
import Uniform2754LatePrefixDormant
import Uniform2754LatePrefixSites

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix

variable {n t j r fee : ℕ} {k : Fin 3} {x y : Ticket} {H : Ticket → Prop}

def directPin (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (t : ℕ)
    (visit far : Bool) (y : Ticket) :=
  pin k t H (directSite (Event.path k x) t far) y ∧
    Event.turn y t = serviceBit (Event.turn x t) visit far

theorem directPin_hit (hy : H y) (visit : Bool)
    (obs : serves (Event.path k x) (Event.path k y) t visit) :
    ∃ far, directPin k x H t visit far y := by
  obtain ⟨far,site,bit,_⟩ := serves_pin _ _ _ _ obs
  exact ⟨far,⟨hy,site⟩,bit⟩

theorem directPin_price (h : Dormant k x j H r fee) (time : r ≤ t) (le : t ≤ j)
    (hi : t ≤ 44) (visit far : Bool) :
    probability (directPin k x H t visit far) ≤ probability H *
      (fee * rate k t (if far then .alternate else .center) (r == 0)) * (1/2) := by
  unfold directPin
  rw [pin_turn h.exposed time (by omega)]
  exact mul_le_mul_of_nonneg_right
    (h.price time le hi (direct_distance (Event.path k x) t far)) (by norm_num)

def pairGoal (w : Path) (t : ℕ) (z : Bool) : GoalSite :=
  if z = w.dir t then .alternate else .outer

theorem pairFar (w : Path) (t : ℕ) (z : Bool) :
    distanceAtLeast (w.site (t+1)) (pairSite w t z) (pairGoal w t z).distance := by
  unfold pairGoal
  have h := pair_distance w t z
  split <;> rename_i e <;> simpa [e,GoalSite.distance] using h

theorem pairPin_price (h : Dormant k x j H r fee) (time : r ≤ t) (le : t < j)
    (hi : t < 44) (z : Bool) :
    probability (pin k (t+1) H (pairSite (Event.path k x) t z)) ≤ probability H *
      (fee * rate k (t+1) (pairGoal (Event.path k x) t z) (r == 0)) :=
  h.price (Nat.le_succ_of_le time) le hi (pairFar _ _ _)

variable {a : Bool} {B : Finset (Fin n)} {d : Fin n → ℕ} {i : Fin n}

theorem direct_age (poolMem : i ∈ candidates (rowFor k n j) t B d a)
    (h : Dormant k x j H (d i) fee) (time : d i ≤ t) {visit far : Bool}
    (hit : directPin k x H t visit far y) :
    oldEnough (rowFor k n j) t a 9 = true := by
  cases a
  · have old := booked_age poolMem
    have age := h.age time (direct_distance (Event.path k x) t far) hit.1
      (Nat.zero_lt_of_lt old)
    unfold phase at old
    simp only [oldEnough,Bool.false_or,decide_eq_true_eq]
    split <;> split at old <;> omega
  · simp [oldEnough]

theorem pair_age (poolMem : i ∈ candidates (rowFor k n j) t B d a)
    (h : Dormant k x j H (d i) fee) (time : d i ≤ t) {z : Bool}
    (hit : pin k (t+1) H (pairSite (Event.path k x) t z) y) :
    oldEnough (rowFor k n j) t a 8 = true := by
  cases a
  · have old := booked_age poolMem
    have age := h.age (Nat.le_succ_of_le time) (pairFar (Event.path k x) t z) hit
      (Nat.zero_lt_of_lt old)
    unfold phase at old
    simp only [oldEnough,Bool.false_or,decide_eq_true_eq]
    split <;> split at old <;> omega
  · simp [oldEnough]

#print axioms directPin_price
#print axioms pairPin_price
#print axioms direct_age
#print axioms pair_age
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
