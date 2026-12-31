import Uniform2752FinalPGuardArrivals
import Uniform2754ChainHistoryCounts
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Reentry.Paired.ChainHistory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
noncomputable section
theorem run_zero_cons (f : ℕ → ℚ) (l : List ℚ) (i : ℕ) :
  Saturate.run f (0 :: l) i = Saturate.run f l i := by
 simp [Saturate.run]
theorem run_zeros (f : ℕ → ℚ) (n : ℕ) (l : List ℚ) (i : ℕ) :
  Saturate.run f (List.replicate n 0 ++ l) i = Saturate.run f l i := by
 induction n with
 | zero => simp
 | succ n ih => rw [List.replicate_succ, List.cons_append, run_zero_cons, ih]
def sideP (c : Kind) : ℚ := ((tightEdge c : ℕ) : ℚ) * 30 / 9984
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
