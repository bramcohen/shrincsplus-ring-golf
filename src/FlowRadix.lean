import FlowWeights
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

-- Kronecker substitution for transition counts. Disjoint CDF channels
-- may be combined linearly before the individual digits are extracted.
def evalRate (x : ℚ) (a : Rate) := a.1 + x*a.2

theorem beyond (l : List Rate) (i : ℕ) (h : l.length < i) : poly l i = 0 := by
  induction l generalizing i with
  | nil => simp [poly,show i ≠ 0 by omega]
  | cons a l ih =>
    simp only [List.length_cons] at h
    rw [poly,ih i (by omega),ih (i-1) (by omega)]
    simp

theorem evalPoly (x : ℚ) (l : List Rate) :
    ∑ i ∈ range (l.length+1), poly l i * x^i = (l.map (evalRate x)).prod := by
  induction l with
  | nil => simp [poly]
  | cons a l ih =>
    simp only [List.length_cons,List.map_cons,List.prod_cons]
    have low : ∑ i ∈ range (l.length+1+1), a.1 * poly l i * x^i =
        a.1 * (l.map (evalRate x)).prod := by
      rw [sum_range_succ,beyond l _ (by omega),←ih,mul_sum]
      simp only [mul_zero,zero_mul,add_zero,mul_assoc]
    have high : ∑ i ∈ range (l.length+1+1), a.2 * (if i=0 then 0 else poly l (i-1)) * x^i =
        x*a.2 * (l.map (evalRate x)).prod := by
      rw [sum_range_succ',←ih,mul_sum]
      simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,if_true,mul_zero,zero_mul,add_zero]
      apply sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    simp only [poly,add_mul,sum_add_distrib,low,high,evalRate]

theorem twoPowers (x : ℚ) (a b : Rate) (k r : ℕ) :
    ∑ i ∈ range (k+r+1), poly (List.replicate k a ++ List.replicate r b) i * x^i =
    evalRate x a ^ k * evalRate x b ^ r := by
  simpa only [List.length_append,List.length_replicate,List.map_append,List.map_replicate,
    List.prod_append,List.prod_replicate] using evalPoly x (List.replicate k a ++ List.replicate r b)

#print axioms twoPowers
end
end Short2755.Primary.Trio.Track.Block.Flow
