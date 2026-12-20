import Uniform2754IncompletePrefixOutlineTotal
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

namespace Stem.Layout

def mixed (M : ℕ → ℚ≥0) (p : ℚ≥0) (q c : ℕ) (a : ℚ) (w : ℕ → ℚ) :=
  a * (premium M q c p : ℚ) + ∑ e ∈ range (q+1-c), w e * (M (e+c) : ℚ)

theorem mix {ι : Type} (S : Finset ι) (a : ι → ℚ) (w : ι → ℕ → ℚ)
    (M : ℕ → ℚ≥0) (P : _root_.Uniform2754.IncompleteRows.Primary) (q c : ℕ)
    (scalar : ∑ i ∈ S, a i ≤ (P.scalar : ℚ))
    (degree : ∀ e ∈ range (q+1-c), ∑ i ∈ S, w i e ≤ (P.degree e : ℚ)) :
    ∑ i ∈ S, mixed M P.p q c (a i) (w i) ≤ (P.mass M q c : ℚ) := by
  simp only [mixed,_root_.Uniform2754.IncompleteRows.Primary.mass,NNRat.cast_add,
    NNRat.cast_mul,NNRat.cast_sum,sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right scalar (by positivity)
  rw [sum_comm]
  refine sum_le_sum fun e he => ?_
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (degree e he) (by positivity)

#print axioms mix
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
