import Uniform2754ChainCompactMixQuote
import Uniform2754ChainCompactEndBlend
namespace Uniform2754.ChainCompact.End
open Finset Uniform2754.Small
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
def sumN (n : ℕ) (f : ℕ → ℕ) := ((List.range (n+1)).map f).sum
theorem castSum (n : ℕ) (f : ℕ → ℕ) :
  (sumN n f:ℚ) = ∑ i ∈ range (n+1), (f i : ℚ) := by
 unfold sumN
 induction n with
 | zero => simp
 | succ n ih =>
   rw [List.range_succ,List.map_append,List.sum_append,Nat.cast_add,ih,sum_range_succ (n:=n+1)]
   simp
end Uniform2754.ChainCompact.End
