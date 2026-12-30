import HeavySetEnd2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def keepLayer (cut : ℕ) (l : Layer) := l.filter fun x => decide (2^cut ≤ x.2)
def dropLayer (cut : ℕ) (l : Layer) := l.filter fun x => decide (x.2 < 2^cut)

def reduced (r : Row) (cut : ℕ) : ℕ → Layer
  | 0 => initial r
  | t+1 => collect ((keepLayer cut (reduced r cut t)).flatMap (edges rankPrice r t))

def dropped (r : Row) (cut t : ℕ) := dropLayer cut (reduced r cut t)
def dropMass (r : Row) (cut t : ℕ) := value pendingWeight (dropped r cut t)

theorem value_split (f : State → ℚ) (cut : ℕ) (l : Layer) :
    value f l = value f (keepLayer cut l) + value f (dropLayer cut l) := by
  unfold keepLayer dropLayer
  induction l with
  | nil => simp [value]
  | cons v l ih =>
    by_cases h : 2^cut ≤ v.2
    · simp [List.filter_cons,h,not_lt.mpr h,value_cons,ih,add_assoc]
    · simp [List.filter_cons,h,lt_of_not_ge h,value_cons,ih,add_left_comm]

theorem drop_le (f : State → ℚ) (l : Layer) (B : ℚ)
    (h : ∀ v ∈ l, f v.1 ≤ B * pendingWeight v.1) :
    value f l ≤ B * value pendingWeight l := by
  induction l with
  | nil => simp [value]
  | cons v l ih =>
    rw [value_cons,value_cons,mul_add,mul_left_comm B (v.2 : ℚ)]
    exact add_le_add (mul_le_mul_of_nonneg_left (h v (by simp)) (Nat.cast_nonneg _))
      (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem retained_step (r : Row) (A : Finset (Cell n)) (cut t : ℕ) (ht : t ≤ r.last) :
    value (onSet r A t) (keepLayer cut (reduced r cut t)) ≤
      value (onSet r A (t+1)) (reduced r cut (t+1)) := by
  rw [reduced,value_collect,set_step r A ht]
  exact value_edges _ (fun v _ => step_bound _ _ _ v.1 v.2 _ (set_nn _ _ _))

theorem dual_step (r : Row) (A : Finset (Cell n)) (cut t : ℕ) (ht : t ≤ r.last)
    (B : ℚ) (bound : ∀ v ∈ dropped r cut t, onSet r A t v.1 ≤ B * pendingWeight v.1) :
    value (onSet r A t) (reduced r cut t) ≤
      value (onSet r A (t+1)) (reduced r cut (t+1)) + B * dropMass r cut t := by
  rw [value_split _ cut]
  exact add_le_add (retained_step r A cut t ht) (drop_le _ _ _ bound)

#print axioms value_split
#print axioms drop_le
#print axioms retained_step
#print axioms dual_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
