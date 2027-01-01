import HeavyEarlyAdvance2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Early

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open Stream (Snapshot keep omitLayer grow tick)
variable {r : Row} {t n cut : ℕ} {p : Snapshot} {A : Finset (Cell n)}

def credit (r : Row) (cut t : ℕ) (A : Finset (Cell n)) (p : Snapshot) :=
  AllCounts r p.1 ∧ value (onSet r A 0) (initial r) ≤
    value (onSet r A t) p.1 + (replayBudget r cut).B t * p.2

def debt (r : Row) (cut t : ℕ) (p : Snapshot) :=
  grow r t (p.2 + value pendingWeight (omitLayer cut t p.1))

theorem fund (h : credit r cut t A p) (le : t ≤ r.last) :
    value (onSet r A 0) (initial r) ≤ value (onSet r A t) (keep cut t p.1) +
      (replayBudget r cut).B (t+1) * debt r cut t p := by
  let b := replayBudget r cut
  have d := drop_le (onSet r A t) (omitLayer cut t p.1) (b.B t) (fun v hv =>
    set_capacity b (step_growth r) A (by omega) v.1 (Stream.omit_ok cut t h.1 v hv))
  refine h.2.trans ?_
  rw [Stream.split_value _ cut t,add_assoc]
  apply add_le_add le_rfl
  refine (add_le_add d le_rfl).trans ?_
  rw [← mul_add,add_comm (value pendingWeight _),b.back t le,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Stream.grow_le _ _ _) (b.nn _ (by omega))

theorem single (h : credit r cut t A p) (le : t ≤ r.last) :
    credit r cut (t+1) A (tick r cut t p) := by
  have a := Stream.keep_ok cut t h.1
  refine ⟨Stream.advance_ok a t,(fund h le).trans (add_le_add ?_ le_rfl)⟩
  rw [set_step r A le]
  exact Stream.advance_bound a t _ (set_nn _ _ _)

def pair (r : Row) (cut t : ℕ) (p : Snapshot) : Snapshot :=
  (advance r t (keep cut t p.1),grow r (t+1) (debt r cut t p))

theorem double (h : credit r cut t A p) (lt : t < r.last) (ph : t%4 = 2) :
    credit r cut (t+2) A (pair r cut t p) := by
  have a := Stream.keep_ok cut t h.1
  let b := replayBudget r cut
  refine ⟨advance_ok a lt,(fund h lt.le).trans (add_le_add ?_ ?_)⟩
  · rw [set_step r A lt.le,set_step r A (Nat.succ_le_of_lt lt)]
    exact advance_bound a lt ph _ (set_nn _ _ _)
  rw [b.back (t+1) lt,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Stream.grow_le _ _ _) (b.nn _ (by omega))

#print axioms fund
#print axioms single
#print axioms double
end ClosePool.Early
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
