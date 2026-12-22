import Uniform2754LateExactPrefixSplit
import Uniform2754LateExactPrefixRound
import Uniform2754LateWeightedTail

/-! A continuation that only sees the survivor count can forget the split
between previously marked and anonymous survivors. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

open Finset

def mix (k : ℕ) (f : ℕ → ℚ) :=
  ((List.range (k+1)).map fun i => (choose k i : ℚ) * f i).sum

theorem list_sum (f : ℕ → ℚ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ, sum_range_succ, ih]

theorem mix_eq (k : ℕ) (f : ℕ → ℚ) :
    mix k f = ∑ s ∈ (range k).powerset, f s.card := by
  rw [countBySize,card_range]
  simp only [mix,choose_eq,nsmul_eq_mul]
  exact list_sum _ _

theorem mix_succ (k : ℕ) (f : ℕ → ℚ) :
    mix (k+1) f = mix k (fun i => f i + f (i+1)) := by
  rw [mix_eq,mix_eq,range_add_one,sum_powerset_insert (by simp),← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  rw [card_insert_of_notMem]
  exact fun e => (notMem_range_self (n:=k)) (mem_powerset.mp hs e)

theorem mix_add (k : ℕ) (f g : ℕ → ℚ) :
    mix k (fun i => f i + g i) = mix k f + mix k g := by
  simp only [mix_eq,sum_add_distrib]

theorem mix_mul (k : ℕ) (d : ℚ) (f : ℕ → ℚ) :
    mix k (fun i => d * f i) = d * mix k f := by
  simp only [mix_eq,mul_sum]

theorem mix_congr (k : ℕ) {f g : ℕ → ℚ} (e : ∀ i ≤ k, f i = g i) :
    mix k f = mix k g := by
  rw [mix_eq,mix_eq]
  exact sum_congr rfl fun s hs => e _ (by simpa using card_le_card (mem_powerset.mp hs))

theorem split_mix (l : List ℕ) (k : ℕ) (f : ℕ → ℚ) :
    ((splitMarks l).map fun m => mix k (fun a => f (a+m.active.length))).sum =
      mix (k+l.length) f := by
  induction l generalizing f with
  | nil => simp [splitMarks]
  | cons x l ih =>
    rw [List.length_cons,←Nat.add_assoc,mix_succ,←ih,splitMarks]
    change (((splitMarks l).flatMap fun m => [keepMark x m,dropMark x m]).map
      fun m => mix k (fun a => f (a+m.active.length))).sum = _
    rw [split_cost]
    apply congrArg List.sum
    apply congrArg (fun g => List.map g (splitMarks l))
    funext m
    simp only [keepMark,dropMark,List.length_cons,←Nat.add_assoc,mix_add]

theorem mix_thin (φ : ℚ) (v : ℕ → ℚ) (k c : ℕ) :
    mix k (fun i => φ^(k-i) * v (c+i) / 2^k) = thin φ v k c := by
  induction k generalizing c with
  | zero => simp [mix_eq,thin]
  | succ k ih =>
    rw [mix_succ,thin,←ih,←ih]
    rw [←mix_mul,←mix_add,div_eq_inv_mul,←mix_mul]
    apply mix_congr
    intro i hi
    rw [show k+1-i=k-i+1 by omega,Nat.add_sub_add_right,
      show c+1+i=c+(i+1) by omega,pow_succ,pow_succ]
    ring

#print axioms split_mix
#print axioms mix_thin
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
