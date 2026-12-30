import Uniform2752LargeFirstFine

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset
noncomputable section
set_option autoImplicit false

theorem fine_upper (x : ℚ) : x ≤ fine true x :=
  refined_upper (fun _ : Unit => x) [] ()
theorem fine_lower (x : ℚ) : fine false x ≤ x :=
  refined_lower (fun _ : Unit => x) [] ()

variable {V : Type} [Fintype V]

def exactPrefix (b : Bool) (g : V → ℚ) (pre : List (Layer V)) (L : Marked V)
    (tail : List (Marked V)) (n : ℚ) :=
  value b (fun i => n * value b g ((L :: tail).map Marked.plain) i +
    once b g (L :: tail) i) pre

def frontValue (b : Bool) (g : V → ℚ) : List (Layer V) → V → ℚ
  | [] => g
  | L :: tail => fun i => fine b (act (matrix L b) (frontValue b g tail) i)

def roundPrefix (b : Bool) (g : V → ℚ) (pre : List (Layer V)) (L : Marked V)
    (tail : List (Marked V)) (n : ℚ) (hn : 0 ≤ n) :=
  frontValue b (fun i => refinedValue b (finishMarked g)
    ((injectNormal L n hn :: tail).map flagged) (false,i)) pre

theorem roundPrefix_upper (g : V → ℚ) (pre : List (Layer V)) (L : Marked V)
    (tail : List (Marked V)) (n : ℚ) (hn : 0 ≤ n) (i : V) :
    exactPrefix true g pre L tail n i ≤ roundPrefix true g pre L tail n hn i := by
  induction pre generalizing i with
  | nil =>
    unfold exactPrefix roundPrefix
    rw [value,frontValue,← folded_value L n hn]
    exact refined_upper _ _ _
  | cons A pre ih =>
    refine (act_mono A true ih i).trans ?_
    exact fine_upper _

theorem roundPrefix_lower (g : V → ℚ) (pre : List (Layer V)) (L : Marked V)
    (tail : List (Marked V)) (n : ℚ) (hn : 0 ≤ n) (i : V) :
    roundPrefix false g pre L tail n hn i ≤ exactPrefix false g pre L tail n i := by
  induction pre generalizing i with
  | nil =>
    unfold exactPrefix roundPrefix
    rw [value,frontValue,← folded_value L n hn]
    exact refined_lower _ _ _
  | cons A pre ih =>
    refine le_trans ?_ (act_mono A false ih i)
    exact fine_lower _

theorem prefix_bound (v g : V → ℚ) (pre : List (Layer V)) (L : Marked V)
    (tail : List (Marked V)) (n : ℚ) (hn : 0 ≤ n) (first : Bool) (hv : ∀ i, 0 ≤ v i) :
    (∑ i, v i * (exactPrefix true g pre L tail n i -
      if first then 0 else exactPrefix false g pre L tail n i)) ≤
    (∑ i, v i * (roundPrefix true g pre L tail n hn i -
      if first then 0 else roundPrefix false g pre L tail n hn i)) := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sub_le_sub (roundPrefix_upper _ _ _ _ _ _ _) ?_) (hv i)
  split
  · exact le_rfl
  · exact roundPrefix_lower _ _ _ _ _ _ _

#print axioms prefix_bound
#print axioms fine_upper
#print axioms fine_lower
#print axioms roundPrefix_upper
#print axioms roundPrefix_lower

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
