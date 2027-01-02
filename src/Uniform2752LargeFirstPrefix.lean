import Uniform2752LargeSweepMatrix
import Mathlib.Data.Fintype.Prod
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
noncomputable section
open Finset
set_option autoImplicit false

variable {Y : Type}

structure Marked (Y : Type) where
  plain : Layer Y
  special : Layer Y

/-- The Boolean says the one permitted modification has already been used. -/
def liftEntry (a b : Y → Y → ℚ) (i j : Bool × Y) :=
  if i.1 = j.1 then a i.2 j.2 else if j.1 then b i.2 j.2 else 0

def flagged (B : Marked Y) : Layer (Bool × Y) where
  common := liftEntry B.plain.common B.special.common
  extra := liftEntry B.plain.extra B.special.extra
  common_nonneg i j := by
    unfold liftEntry
    split
    · exact B.plain.common_nonneg _ _
    split
    · exact B.special.common_nonneg _ _
    exact le_rfl
  extra_nonneg i j := by
    unfold liftEntry
    split
    · exact B.plain.extra_nonneg _ _
    split
    · exact B.special.extra_nonneg _ _
    exact le_rfl

variable [Fintype Y]

def finishMarked (g : Y → ℚ) (i : Bool × Y) := if i.1 then g i.2 else 0

def once (b : Bool) (g : Y → ℚ) : List (Marked Y) → Y → ℚ
  | [] => fun _ => 0
  | L :: tail => fun i =>
      act (matrix L.plain b) (once b g tail) i +
      act (matrix L.special b) (value b g (tail.map Marked.plain)) i

theorem flagged_value (b : Bool) (g : Y → ℚ) (ls : List (Marked Y)) (i : Y) (used : Bool) :
    value b (finishMarked g) (ls.map flagged) (used,i) =
      if used then value b g (ls.map Marked.plain) i else once b g ls i := by
  induction ls generalizing i used with
  | nil => cases used <;> simp [value,once,finishMarked]
  | cons B tail ih =>
    cases used <;> cases b <;>
      simp [value,once,act,Fintype.sum_prod_type,matrix,ih,flagged,liftEntry,add_comm]

def startMarked (v : Y → ℚ) (normal : ℚ) (i : Bool × Y) :=
  if i.1 then v i.2 * normal else v i.2

def exactMarked (v g : Y → ℚ) (normal : ℚ) (ls : List (Marked Y)) (b : Bool) :=
  ∑ i, v i * (normal * value b g (ls.map Marked.plain) i + once b g ls i)

theorem exact_flag (v g : Y → ℚ) (normal : ℚ) (ls : List (Marked Y)) (b : Bool) :
    (∑ i, startMarked v normal i * value b (finishMarked g) (ls.map flagged) i) =
      exactMarked v g normal ls b := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [startMarked,flagged_value,if_true,Bool.false_eq_true,if_false,mul_add,mul_assoc]

theorem marked_le (v g : Y → ℚ) (normal : ℚ) (ls : List (Marked Y)) (first : Bool)
    (hv : ∀ i, 0 ≤ v i) (hn : 0 ≤ normal) :
    exactMarked v g normal ls true - (if first then 0 else exactMarked v g normal ls false) ≤
      quote (startMarked v normal) (finishMarked g) (ls.map flagged) first := by
  have h := term_le (startMarked v normal) (finishMarked g) (ls.map flagged) first
    (fun i => by unfold startMarked; split; exact mul_nonneg (hv _) hn; exact hv _)
  refine le_trans (le_of_eq ?_) h
  cases first <;> simp only [term,if_true,Bool.false_eq_true,if_false,crossed_eq,
    mul_sub,sum_sub_distrib,exact_flag,sub_zero]
end
noncomputable section
open Finset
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
end
noncomputable section
open Finset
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
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
