import Uniform2752LargeSweepMatrix
import Mathlib.Data.Fintype.Prod

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset
noncomputable section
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

#print axioms marked_le
#print axioms flagged_value
#print axioms exact_flag

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
