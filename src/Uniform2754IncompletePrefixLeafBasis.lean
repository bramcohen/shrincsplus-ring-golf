import Uniform2754IncompleteReuse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem

def degreeBasis (c d e b : ℕ) : ℚ := if d+b = e+c then 1 else 0

theorem degreeBasisNN (c d e b : ℕ) : 0 ≤ degreeBasis c d e b := by
  unfold degreeBasis
  split <;> norm_num

theorem leafBasis (M : ℕ → ℚ≥0) (q c d b : ℕ) :
    Stopped.leaf M q c d b =
      ∑ e ∈ range (q+1-c), degreeBasis c d e b * (M (e+c) : ℚ) := by
  unfold Stopped.leaf
  split
  · rename_i h
    have m : d+b-c ∈ range (q+1-c) := mem_range.mpr (by omega)
    rw [sum_eq_single_of_mem _ m]
    · simp [degreeBasis,Nat.sub_add_cancel h.1]
    intro e _ diff
    simp [degreeBasis,show d+b ≠ e+c by omega]
  symm
  refine sum_eq_zero fun e he => ?_
  have := mem_range.mp he
  simp [degreeBasis,show d+b ≠ e+c by omega]

#print axioms leafBasis
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
