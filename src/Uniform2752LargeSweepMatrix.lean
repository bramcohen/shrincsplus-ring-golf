import Mathlib.Data.Rat.Floor
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-! First crossing and directed rounding of two nested sweep caps. -/
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset
noncomputable section

/-- Before crossing the preceding endpoint a transition is either
permitted at both caps or permitted only at the current cap. -/
structure Layer (X : Type) where
  common : X → X → ℚ
  extra : X → X → ℚ
  common_nonneg : ∀ i j, 0 ≤ common i j
  extra_nonneg : ∀ i j, 0 ≤ extra i j

variable {X : Type} [Fintype X]

def matrix (L : Layer X) (upper : Bool) (i j : X) :=
  L.common i j + if upper then L.extra i j else 0

def act (M : X → X → ℚ) (v : X → ℚ) (i : X) := ∑ j, M i j * v j

theorem act_mono (L : Layer X) (b : Bool) {v w : X → ℚ} (h : ∀ j, v j ≤ w j) (i : X) :
    act (matrix L b) v i ≤ act (matrix L b) w i := by
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) ?_
  apply add_nonneg (L.common_nonneg i j)
  split
  · exact L.extra_nonneg i j
  · exact le_rfl

def value (b : Bool) (g : X → ℚ) : List (Layer X) → X → ℚ
  | [] => g
  | L :: tail => act (matrix L b) (value b g tail)

/-- Charge paths which use at least one extra transition by their first such step. -/
def crossed (g : X → ℚ) : List (Layer X) → X → ℚ
  | [] => fun _ => 0
  | L :: tail => fun i =>
      act L.common (crossed g tail) i + act L.extra (value true g tail) i

theorem crossed_eq (g : X → ℚ) (layers : List (Layer X)) (i : X) :
    crossed g layers i = value true g layers i - value false g layers i := by
  induction layers generalizing i with
  | nil => simp [crossed,value]
  | cons L tail ih =>
    simp only [crossed,value,act,ih,matrix,if_true,Bool.false_eq_true,if_false,add_zero,
      ← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring


/-- Use a common grid at the terminal column and after every block. -/
def grid (b : Bool) (x : ℚ) : ℚ :=
  if b then (⌈x * 2^176⌉ : ℤ) / (2^176 : ℚ)
  else (⌊x * 2^176⌋ : ℤ) / (2^176 : ℚ)

theorem grid_upper (x : ℚ) : x ≤ grid true x := by
  simp only [grid,if_true]
  exact (le_div_iff₀ (by positivity : (0:ℚ) < 2^176)).mpr (Int.le_ceil _)

theorem grid_lower (x : ℚ) : grid false x ≤ x := by
  simp only [grid,Bool.false_eq_true,if_false]
  exact (div_le_iff₀ (by positivity : (0:ℚ) < 2^176)).mpr (Int.floor_le _)

def directed (b : Bool) (g : X → ℚ) : List (Layer X) → X → ℚ
  | [] => fun i => grid b (g i)
  | L :: tail => fun i => grid b (act (matrix L b) (directed b g tail) i)

theorem upper (g : X → ℚ) (ls : List (Layer X)) (i : X) :
    value true g ls i ≤ directed true g ls i := by
  induction ls generalizing i with
  | nil => exact grid_upper _
  | cons L tail ih => exact (act_mono L true ih i).trans (grid_upper _)

theorem lower (g : X → ℚ) (ls : List (Layer X)) (i : X) :
    directed false g ls i ≤ value false g ls i := by
  induction ls generalizing i with
  | nil => exact grid_lower _
  | cons L tail ih => exact (grid_lower _).trans (act_mono L false ih i)

theorem crossed_le (g : X → ℚ) (ls : List (Layer X)) (i : X) :
    crossed g ls i ≤ directed true g ls i - directed false g ls i := by
  rw [crossed_eq]
  exact sub_le_sub (upper g ls i) (lower g ls i)

def term (initial g : X → ℚ) (ls : List (Layer X)) (first : Bool) : ℚ :=
  ∑ i, initial i * (if first then value true g ls i else crossed g ls i)

def quote (initial g : X → ℚ) (ls : List (Layer X)) (first : Bool) : ℚ :=
  (∑ i, initial i * directed true g ls i) -
    if first then 0 else ∑ i, initial i * directed false g ls i

theorem term_le (initial g : X → ℚ) (ls : List (Layer X)) (first : Bool)
    (h : ∀ i, 0 ≤ initial i) : term initial g ls first ≤ quote initial g ls first := by
  cases first
  · simp only [term,quote,Bool.false_eq_true,if_false,← sum_sub_distrib,← mul_sub]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (crossed_le g ls i) (h i)
  · simp only [term,quote,if_true,sub_zero]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (upper g ls i) (h i)

#print axioms act_mono
#print axioms crossed_eq
#print axioms grid_upper
#print axioms grid_lower
#print axioms upper
#print axioms lower
#print axioms crossed_le
#print axioms term_le

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
