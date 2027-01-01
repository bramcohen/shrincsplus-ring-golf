import SignLogCapWalkBudget2752

/-! A suspended partner scan charges only the newly examined suffix.
The last batch need not finish. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open LogHeads.Bucket.Site.ChildInsert
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def tested (n r : Nat) := n/2 * ((n+1)/2) + r

theorem tested_scan (n r k : Nat) : tested n (r+k) = tested n r + k :=
  (Nat.add_assoc _ _ _).symm

theorem tested_advance (n : Nat) : tested n ((n+1)/2) = tested (n+1) 0 := by
  unfold tested
  rw [show (n+1+1)/2 = n/2+1 by omega,Nat.add_zero,Nat.mul_add,Nat.mul_one,
    Nat.mul_comm ((n+1)/2)]
  rfl

theorem tested_bound {n r c : Nat} (active : n/2 + 1 ≤ c)
    (peer : (n+1)/2 ≤ c) (offset : r ≤ (n+1)/2) :
    tested n r ≤ c*c := by
  have step : tested n r ≤ tested n ((n+1)/2) := Nat.add_le_add_left offset _
  rw [tested_advance] at step
  apply Nat.le_trans step
  unfold tested
  exact Nat.mul_le_mul peer (by omega)

theorem tested_idle {n c : Nat} (left : (n+1)/2 ≤ c) (right : n/2 ≤ c) :
    tested n 0 ≤ c*c := by
  rw [tested,Nat.add_zero]
  exact Nat.mul_le_mul right left

def twins (n : Nat) := n*(n-1)/2

theorem twins_step (n : Nat) : twins (n+1) = twins n + n := by
  have eq : n*(n-1) + n = n*n := by
    cases n with
    | zero => rfl
    | succ k => rw [Nat.succ_sub_one,← Nat.mul_succ]
  unfold twins
  rw [Nat.succ_sub_one,Nat.succ_mul]
  omega

theorem twins_bound {n probes c : Nat} (room : n < c) (work : probes ≤ n) :
    twins n + probes ≤ twins c := by
  have first := Nat.add_le_add_left work (twins n)
  rw [← twins_step] at first
  apply Nat.le_trans first
  exact Nat.div_le_div_right (Nat.mul_le_mul room (Nat.sub_le_sub_right room 1))

#print axioms tested_scan
#print axioms tested_advance
#print axioms tested_bound
#print axioms tested_idle
#print axioms twins_step
#print axioms twins_bound
end Alias29.U2752.LogCap.OwnerWalk
