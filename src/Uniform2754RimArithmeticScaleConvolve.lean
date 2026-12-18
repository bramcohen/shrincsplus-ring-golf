import Uniform2754RimArithmeticScaleJoin
import Mathlib.Data.Nat.Choose.Sum

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
set_option maxHeartbeats 1400000

private theorem binomialList (A d e r : ℕ) :
    ((A:ℤ) - ((d+e : ℕ):ℤ))^r =
      ((List.range (r+1)).map fun k =>
        ((A:ℤ)-d)^k * ((0:ℤ)-e)^(r-k) * (r.choose k:ℤ)).sum := by
  have rangeEq (n : ℕ) (g : ℕ → ℤ) :
      (∑ k ∈ Finset.range n, g k) = ((List.range n).map g).sum := by
    induction n with
    | zero => simp
    | succ n ih => simp [Finset.sum_range_succ,List.range_succ,ih]
  rw [show (A:ℤ) - ((d+e : ℕ):ℤ) = ((A:ℤ)-d) + ((0:ℤ)-e) by omega,add_pow,rangeEq]

/-- Prefix and suffix costs are signed histograms. Only their separate
moments are needed at a fixed output cut. -/
def costConvolution (A : ℕ) (D E : Hist ℕ) (r : ℕ) : ℤ :=
  ((List.range (r+1)).map fun k =>
    costMoment A D k * costMoment 0 E (r-k) * (r.choose k:ℤ)).sum

theorem costConvolution_eq (A : ℕ) (D E : Hist ℕ) (r : ℕ) :
    costConvolution A D E r =
      eval D (fun d => eval E (fun e => ((A:ℤ) - ((d+e : ℕ):ℤ))^r)) := by
  simp only [costConvolution,costMoment,binomialList,eval_map_sum,
    eval_right,eval_left,Nat.cast_zero]

/-- A vanishing cost moment needs no downstream table lookup. Each
remaining lookup is shared by all prefix and suffix costs at this cut. -/
def fastCombined (A : ℕ) (T : Moments) (D : Hist ℕ) (L : Hist (Cut × ℕ)) (i b : ℕ) : ℤ :=
  ((grouped L).map fun t => ((List.range (b+1)).map fun j =>
    let m := costConvolution A D t.2 (b-j)
    if m = 0 then 0 else (b.choose j : ℤ) * m * T t.1 i j).sum).sum

theorem fastCombined_eq (A : ℕ) (T : Moments) (D : Hist ℕ) (L : Hist (Cut × ℕ)) (i b : ℕ) :
    fastCombined A T D L i b = combined A T D L i b := by
  have g (d : ℕ) := grouped_sum (α:=Cut) (β:=ℕ) L (fun v e =>
    ((List.range (b+1)).map fun j =>
      (b.choose j : ℤ) * ((A:ℤ)-((d+e:ℕ):ℤ))^(b-j) * T v i j).sum)
  have skip (x m y : ℤ) : (if m = 0 then 0 else x*m*y) = x*m*y := by
    by_cases h : m=0 <;> simp [h]
  simp only [fastCombined,skip,combined,merge_eq,eval_offset,← g]
  simp only [eval_map_sum,
    eval_right,eval_left,costConvolution_eq]

#print axioms fastCombined_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
