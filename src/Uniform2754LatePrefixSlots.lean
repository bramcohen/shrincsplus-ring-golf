import Uniform2754LatePrefixFold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Charge a group of slots by allowing a bounded number to have stale
observations. The second helper of a pair uses the same bound on a
smaller pool. No independence of slot classes is needed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
variable {I : Type}

theorem group_bound (s : Finset I) (old : I → Prop) [DecidablePred old]
    (f : I → ℕ) {hi lo cap : ℕ} (le : lo ≤ hi)
    (all : ∀ i ∈ s, f i ≤ hi) (fresh : ∀ i ∈ s, ¬old i → f i ≤ lo)
    (few : (s.filter old).card ≤ cap) :
    ∑ i ∈ s, f i ≤
      if s.card ≤ cap then s.card * hi else cap*hi + (s.card-cap)*lo := by
  split
  · simpa using sum_le_sum all
  · rename_i big
    have part (i : I) (h : i ∈ s) : f i ≤ lo + (if old i then hi-lo else 0) := by
      split
      · have := all i h
        omega
      · rename_i no
        have := fresh i h no
        omega
    calc
      _ ≤ ∑ i ∈ s, (lo + if old i then hi-lo else 0) := sum_le_sum part
      _ = s.card * lo + (s.filter old).card * (hi-lo) := by
        rw [sum_add_distrib, ←sum_filter]
        simp
      _ ≤ s.card * lo + cap * (hi-lo) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ few) _
      _ = cap*hi + (s.card-cap)*lo := by
        rw [Nat.mul_sub, Nat.sub_mul]
        have := Nat.mul_le_mul_left cap le
        have := Nat.mul_le_mul_right lo (Nat.le_of_not_ge big)
        omega

theorem point_mono (u date dist : ℕ) (v : Bool) :
    point u date dist true ≤ point u date dist v := by
  cases v
  · unfold point
    simp only [Bool.true_or, ↓reduceIte, max_eq_left (Nat.zero_le _)]
    exact le_max_left _ _
  · exact le_rfl

def State.stale (s : State) (r : Row) := if s.group = 7 then r.lanes else 2*s.group

theorem total_bound (s : State) (r : Row) (t date dist : ℕ) (a : Bool)
    (pool : Finset I) (old : I → Prop) [DecidablePred old] (f : I → ℕ)
    (all : ∀ i ∈ pool, f i ≤ point r.width date dist (a && t < r.start))
    (fresh : a = true → ∀ i ∈ pool, ¬old i → f i ≤ point r.width date dist true)
    (few : a = true → (pool.filter old).card ≤ s.stale r) :
    ∑ i ∈ pool, f i ≤ s.total r t a date dist pool.card := by
  cases a
  · simpa [State.total] using sum_le_sum all
  · simpa [State.total, State.stale] using
      group_bound pool old f (point_mono _ _ _ _) all (fresh rfl) (few rfl)

theorem ordered_pairs [DecidableEq I] (p q : Finset I) (f g : I → ℕ)
    {a b : ℕ} (first : ∑ i ∈ p, f i ≤ a) (second : ∀ i ∈ p, ∑ j ∈ q.erase i, g j ≤ b) :
    ∑ i ∈ p, ∑ j ∈ q.erase i, f i * g j ≤ a*b := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ first)
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [←mul_sum]
  exact Nat.mul_le_mul_left _ (second i hi)

#print axioms total_bound
#print axioms ordered_pairs
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
