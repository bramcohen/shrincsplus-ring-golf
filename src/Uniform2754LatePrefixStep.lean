import Uniform2754LatePrefixLinear
import Uniform2754LatePrefixRound
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! Each rational step is bounded by the integer implementation on
every nonnegative continuation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

def updated (t : ℕ) (s : State) (m : Marks) (v : Move) :=
  m.update s.center (2^(t%4)) v.check

def closing (r : Row) (t : ℕ) := t%4 == 3 || t == r.last

def target (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move) : State :=
  let flags := if t >= r.start && (v.extra || (t >= r.block && (s.center != 0 || v.fresh)))
    then s.flags ||| flag r t else s.flags
  ⟨v.center,s.count + v.added,v.pending,flags,s.group,
    if closing r t then {} else (updated t s m v).sort⟩

def multiplier (price : Price) (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move) : ℚ :=
  let x := updated t s m v
  if closing r t then (price t (t == r.last) (x.active ++ x.retired) : ℚ) / unit else 1

def amount (price : Price) (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move) : ℚ :=
  v.weight / (2:ℚ)^v.shift * multiplier price r t s m v

theorem amount_nn (price : Price) (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move) :
    0 ≤ amount price r t s m v := by
  unfold amount multiplier
  dsimp only
  split <;> positivity

theorem value_emit (price : Price) (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move)
    (f : State → ℚ) (nn : ∀ z, 0 ≤ f z) :
    amount price r t s m v * f (target r t s m v) ≤ value f (emit price r t s m v) := by
  unfold emit
  split
  · rename_i h
    simp [amount,h,value]
  dsimp only
  rw [value_cons, show value f [] = 0 from rfl, add_zero]
  apply mul_le_mul_of_nonneg_right _ (nn _)
  unfold amount multiplier
  dsimp only
  unfold closing
  split
  · exact emit_bound _ _ _
  · rw [mul_one, ←Nat.cast_ofNat (R:=ℚ) (n:=2), ←Nat.cast_pow]
    exact ceilDiv_bound _ (by positivity)

def stepValue (price : Price) (r : Row) (t : ℕ) (source : State)
    (f : State → ℚ) (d : Transition) : ℚ :=
  let s := source.reset r t
  amount price r t s d.1 d.2 * f (target r t s d.1 d.2)

theorem transition_bound (price : Price) (r : Row) (t : ℕ) (s : State)
    (w : ℕ) (d : Transition) (f : State → ℚ) (nn : ∀ z, 0 ≤ f z) :
    w * stepValue price r t s f d ≤ value f (applyTransition price r t s w d) := by
  refine le_trans (le_of_eq ?_) (value_emit price r t (s.reset r t) d.1 (scaleMove w d.2) f nn)
  let u := s.reset r t
  change (w : ℚ) * ((d.2.weight / (2 : ℚ)^d.2.shift * multiplier price r t u d.1 d.2) *
      f (target r t u d.1 d.2)) =
    ((↑(w*d.2.weight) : ℚ) / (2 : ℚ)^d.2.shift * multiplier price r t u d.1 d.2) *
      f (target r t u d.1 d.2)
  rw [Nat.cast_mul, ←mul_assoc, ←mul_assoc, ←mul_div_assoc]

def step (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State) :=
  ((expand r t s).map (stepValue price r t s f)).sum

theorem step_nn (price : Price) (r : Row) (t : ℕ) (f : State → ℚ)
    (nn : ∀ z, 0 ≤ f z) (s : State) : 0 ≤ step price r t f s := by
  apply List.sum_nonneg
  intro v hv
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
  exact mul_nonneg (amount_nn _ _ _ _ _ _) (nn _)

theorem step_bound (price : Price) (r : Row) (t : ℕ) (s : State) (w : ℕ)
    (f : State → ℚ) (nn : ∀ z, 0 ≤ f z) :
    w * step price r t f s ≤ value f (edges price r t (s,w)) := by
  rw [edges_expand,step]
  induction expand r t s with
  | nil => simp [value]
  | cons d l ih =>
    have plus (a b : Layer) : value f (a ++ b) = value f a + value f b := by
      simp [value]
    rw [List.map_cons,List.sum_cons,mul_add,List.flatMap_cons,plus]
    exact add_le_add (transition_bound price r t s w d f nn) ih

#print axioms step_bound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
