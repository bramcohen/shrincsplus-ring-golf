import HeavyThin2752
import Uniform2754LatePrefixSplit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool

def binom (n : ℕ) (f : ℕ → ℚ) :=
  ∑ i ∈ range (n+1), (n.choose i : ℚ) * f i

theorem pascal (n : ℕ) (f : ℕ → ℚ) :
    binom n (fun i => f i + f (i+1)) = binom (n+1) f := by
  have h : ∑ i ∈ range (n+1), (n.choose i : ℚ) * f i =
      ∑ i ∈ range (n+1), (n.choose (i+1) : ℚ) * f (i+1) + f 0 := by
    rw [sum_range_succ' (fun i => (n.choose i : ℚ) * f i),
      sum_range_succ (fun i => (n.choose (i+1) : ℚ) * f (i+1))]
    simp
  unfold binom
  simp only [mul_add,sum_add_distrib]
  rw [h,sum_range_succ' (fun i => ((n+1).choose i : ℚ) * f i)]
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,
    Nat.choose_zero_right,Nat.cast_one,one_mul]
  ring

theorem thinning (xs : List ℕ) (n : ℕ) (f : ℕ → ℚ) :
    ((splitMarks xs).map fun m => binom n (fun a => f (a+m.active.length))).sum =
      binom (n+xs.length) f := by
  induction xs generalizing f with
  | nil => simp [splitMarks]
  | cons x xs ih =>
    rw [splitMarks,List.length_cons,Nat.add_succ,← pascal,← ih]
    let F := fun m : Marks => binom n (fun a => f (a+m.active.length))
    refine (split_cost x (splitMarks xs) F).trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro m _
    simp only [F,dropMark,keepMark,List.length_cons,binom,Nat.add_succ,mul_add,sum_add_distrib]

theorem thin_sum {xs : List ℕ} {k : ℕ} (le : xs.length ≤ k) (f : ℕ → ℚ) :
    ((splitMarks xs).map fun m =>
      ((List.range (k-xs.length+1)).map fun a =>
        (choose (k-xs.length) a : ℚ) * f (a+m.active.length)).sum).sum =
      ((List.range (k+1)).map fun a => (choose k a : ℚ) * f a).sum := by
  have b (n : ℕ) (g : ℕ → ℚ) :
      ((List.range (n+1)).map fun i => (choose n i : ℚ) * g i).sum = binom n g := by
    rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    simp only [choose_eq,binom]
  rw [b k f]
  have e := thinning xs (k-xs.length) f
  rw [Nat.sub_add_cancel le] at e
  refine Eq.trans ?_ e
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  exact b _ (fun a => f (a+m.active.length))

#print axioms pascal
#print axioms thinning
#print axioms thin_sum
end ClosePool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
