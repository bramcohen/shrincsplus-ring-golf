import Uniform2752LargeFirstMarked

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset
noncomputable section
set_option autoImplicit false

def fine (b : Bool) (x : ℚ) : ℚ :=
  if b then (⌈x * 2^200⌉ : ℤ) / (2^200 : ℚ)
  else (⌊x * 2^200⌋ : ℤ) / (2^200 : ℚ)

theorem rescale (b : Bool) (x : ℚ) :
    grid b (x * 2^24) = fine b x * 2^24 := by
  have h : x * 2^24 * 2^176 = x * (2:ℚ)^200 := by rw [mul_assoc,← pow_add]
  cases b <;> simp only [grid,fine,if_true,Bool.false_eq_true,if_false,h] <;> ring

variable {Z : Type} [Fintype Z]

def refinedValue (b : Bool) (g : Z → ℚ) : List (Layer Z) → Z → ℚ
  | [] => fun i => fine b (g i)
  | L :: tail => fun i => fine b (act (matrix L b) (refinedValue b g tail) i)

theorem rescale_value (b : Bool) (g : Z → ℚ) (ls : List (Layer Z)) (i : Z) :
    directed b (fun j => g j * 2^24) ls i = refinedValue b g ls i * 2^24 := by
  induction ls generalizing i with
  | nil => exact rescale b _
  | cons L ls ih =>
    simp only [directed,refinedValue,act,ih,← mul_assoc,← sum_mul,rescale]

theorem refined_upper (g : Z → ℚ) (ls : List (Layer Z)) (i : Z) :
    value true g ls i ≤ refinedValue true g ls i := by
  have up (x : ℚ) : x ≤ fine true x := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < 2^24)
    rw [← rescale]
    exact grid_upper _
  induction ls generalizing i with
  | nil => exact up _
  | cons L ls ih => exact (act_mono L true ih i).trans (up _)

theorem refined_lower (g : Z → ℚ) (ls : List (Layer Z)) (i : Z) :
    refinedValue false g ls i ≤ value false g ls i := by
  have down (x : ℚ) : fine false x ≤ x := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < 2^24)
    rw [← rescale]
    exact grid_lower _
  induction ls generalizing i with
  | nil => exact down _
  | cons L ls ih => exact (down _).trans (act_mono L false ih i)

variable {Y : Type} [Fintype Y]

def mixLayer (A B : Layer Y) (n : ℚ) (hn : 0 ≤ n) : Layer Y where
  common i j := n*A.common i j + B.common i j
  extra i j := n*A.extra i j + B.extra i j
  common_nonneg i j := add_nonneg (mul_nonneg hn (A.common_nonneg i j)) (B.common_nonneg i j)
  extra_nonneg i j := add_nonneg (mul_nonneg hn (A.extra_nonneg i j)) (B.extra_nonneg i j)

def injectNormal (L : Marked Y) (n : ℚ) (hn : 0 ≤ n) : Marked Y :=
  ⟨L.plain,mixLayer L.plain L.special n hn⟩

theorem once_normal (L : Marked Y) (n : ℚ) (hn : 0 ≤ n)
    (tail : List (Marked Y)) (g : Y → ℚ) (b : Bool) (i : Y) :
    once b g (injectNormal L n hn :: tail) i =
      n * value b g ((L :: tail).map Marked.plain) i + once b g (L :: tail) i := by
  simp only [List.map_cons,once,value,injectNormal,act,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  cases b <;> simp only [matrix,mixLayer,Bool.false_eq_true,if_false,if_true] <;> ring

theorem folded_value (L : Marked Y) (n : ℚ) (hn : 0 ≤ n)
    (tail : List (Marked Y)) (g : Y → ℚ) (b : Bool) (i : Y) :
    value b (finishMarked g) ((injectNormal L n hn :: tail).map flagged) (false,i) =
      n * value b g ((L :: tail).map Marked.plain) i + once b g (L :: tail) i := by
  rw [flagged_value, if_neg (by decide : ¬ false = true), once_normal]

#print axioms folded_value
#print axioms rescale_value
#print axioms refined_lower
#print axioms refined_upper
#print axioms rescale
#print axioms once_normal

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
