import Uniform2754LateWeightedDraw

/-! Reusing a released lane removes one inactive-lane factor before reset.
After reset selecting a new lane adds one counted-lane factor. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


def inactive (r : Row) (t : ℕ) (s : State) :=
  if t < r.start then s.count - s.busy else s.group

def age (r : Row) (t : ℕ) := if t < r.start then t else t-r.start

def scaling (r : Row) (t : ℕ) (U L : ℚ) (a : Bool) :=
  if t < r.start then (if a then 1 else 1/L) else (if a then U else 1)

def draw (r : Row) (t : ℕ) (s : State) (U L : ℚ) (d dist limit : ℕ)
    (a : Bool) (n : ℕ) :=
  if a || age r t ≥ limit then
    scaling r t U L a * ((s.total r t a d dist n : ℚ)/unit)
  else 0

def rates (r : Row) (t : ℕ) (U L : ℚ) (d dist limit : ℕ) : Rates :=
  let lo := pt r d dist true
  let hi := pt r d dist false
  let ret := if age r t ≥ limit then hi else 0
  if t < r.start then ⟨lo,ret/L⟩ else ⟨max (U*lo) ret,U*hi⟩

variable {U L : ℚ} {r : Row} {t d dist limit : ℕ} {s : State}

theorem scaling_nn (hu : 1 ≤ U) (hl : 1 ≤ L) (a : Bool) :
    0 ≤ scaling r t U L a := by
  have : 0 < L := by linarith
  unfold scaling
  split <;> cases a <;> simp <;> positivity

theorem draw_nn (hu : 1 ≤ U) (hl : 1 ≤ L) (a : Bool) (n : ℕ) :
    0 ≤ draw r t s U L d dist limit a n := by
  unfold draw
  split
  · exact mul_nonneg (scaling_nn hu hl _) (by positivity)
  · exact le_rfl

theorem draw_le (hu : 1 ≤ U) (hl : 1 ≤ L) (a : Bool) {n m : ℕ} (le : n ≤ m) :
    draw r t s U L d dist limit a n ≤ draw r t s U L d dist limit a m := by
  unfold draw
  split
  · exact mul_le_mul_of_nonneg_left (total_grow a le) (scaling_nn hu hl _)
  · exact le_rfl

theorem draw_old :
    draw r t s U L d dist limit false (s.slots r false) =
      (if t < r.start then (if age r t ≥ limit then pt r d dist false else 0)/L
       else if age r t ≥ limit then pt r d dist false else 0) * (s.slots r false : ℚ) := by
  simp only [draw,scaling,Bool.false_or,decide_eq_true_eq,State.total,
    Bool.false_and,Bool.not_false,Bool.true_or,if_true,Bool.false_eq_true,if_false,
    Nat.cast_mul,pt]
  by_cases h : age r t ≥ limit <;> by_cases e : t < r.start <;> simp [h,e] <;> ring

theorem draw_new :
    draw r t s U L d dist limit true (s.slots r true) =
      if t < r.start then pt r d dist true * (s.slots r true : ℚ)
      else U * (pt r d dist false * (min s.group (s.slots r true) : ℕ) +
        pt r d dist true * (↑(s.slots r true-min s.group (s.slots r true)) : ℚ)) := by
  simp only [draw,Bool.true_or,if_true,total_formula,scaling]
  split
  next h =>
    simp only [decide_eq_true h,one_mul,Nat.cast_sub (min_le_right _ _)]
    ring
  next h => simp [h]

#print axioms draw_new
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
