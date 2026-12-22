import Uniform2754OrderedStartOverflow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Contacts Batch OrderedViews
open scoped Classical
noncomputable section
set_option maxHeartbeats 9200000
set_option maxRecDepth 50000
set_option Elab.async false

namespace Start.Pooled



def loads : Finset ℕ := Icc 29 53

def overByWidth (k : Fin 3) := ∑ n ∈ loads, excess k n

theorem over16 : overByWidth 0 ≤ 117 / 2^20 := by decide +kernel
theorem over32 : overByWidth 1 ≤ 1 / 2^20 := by decide +kernel
theorem over64 : overByWidth 2 ≤ 1 / 2^20 := by decide +kernel

theorem overTotal : (∑ k, overByWidth k) ≤ 119 / 2^20 := by
  rw [Fin.sum_univ_three]
  exact (add_le_add (add_le_add over16 over32) over64).trans (by norm_num)

theorem overflowBound (s : Fin 3 → ℕ → CellSet)
    (last : ∀ k, ∀ n ∈ loads, Terminal12 k n) :
    (∑ k, ∑ n ∈ loads, ∑ z ∈ s k n, commonPrice k n * clipCost k n z.1 z.2 boundaries) ≤
      119 / 2^20 :=
  (sum_le_sum fun k _ => sum_le_sum fun n hn => overflowCharge k n (s k n) (last k n hn)).trans
    overTotal

#print axioms overflowBound
end Start.Pooled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
