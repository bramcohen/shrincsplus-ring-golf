import Uniform2754LatePrefixNested
import Uniform2754LatePrefixSplit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def binomial (n : ℕ) (f : ℕ → ℚ) :=
  ∑ i ∈ range (n+1), (n.choose i : ℚ) * f i

theorem pascal (n : ℕ) (f : ℕ → ℚ) :
    binomial (n+1) f = binomial n f + binomial n (fun i => f (i+1)) := by
  have e : (∑ i ∈ range (n+1), (n.choose (i+1) : ℚ) * f (i+1)) + f 0 =
      binomial n f := by
    have h := sum_range_succ' (fun i => (n.choose i : ℚ) * f i) (n+1)
    rw [sum_range_succ] at h
    simpa [binomial,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)] using h.symm
  unfold binomial at *
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,
    Nat.choose_zero_right,Nat.cast_one,one_mul]
  rw [←e]
  ac_rfl

theorem binomial_add (n : ℕ) (f g : ℕ → ℚ) :
    binomial n (fun i => f i + g i) = binomial n f + binomial n g := by
  simp only [binomial,mul_add,sum_add_distrib]

theorem splitBinomial (l : List ℕ) (n : ℕ) (f : ℕ → ℚ) :
    ((splitMarks l).map fun m => binomial n (fun i => f (i + m.active.length))).sum =
      binomial (n+l.length) f := by
  induction l generalizing f with
  | nil => simp [splitMarks]
  | cons x l ih =>
    rw [splitMarks]
    erw [split_cost x (splitMarks l)]
    have h := ih (fun i => f i + f (i+1))
    simp only [binomial_add] at h
    simp only [keepMark,dropMark,List.length_cons,←Nat.add_assoc]
    rw [h,pascal]

theorem listBinomial (n : ℕ) (f : ℕ → ℚ) :
    ((List.range (n+1)).map fun i => (choose n i : ℚ) * f i).sum = binomial n f := by
  have eq : (List.range (n+1)).toFinset = range (n+1) := by ext; simp
  rw [←List.sum_toFinset _ List.nodup_range,eq]
  simp only [choose_eq,binomial]

#print axioms splitBinomial
#print axioms listBinomial
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
