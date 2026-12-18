import FlowRadix
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable (x : ℚ) (t : Fin 14) (b : Bool) (k r : ℕ)
def evalCDF (v : Vec) (u : Signs) :=
  if test v u 0 then
    evalRate x (scaled (units t) (slotPair b t v u .present))^k *
    evalRate x (scaled (units t*1024) (slotPair b t v u .start))^r
  else 0

theorem radixCDF (v : Vec) (u : Signs) :
    ∑ n ∈ range (k+r+1), rawCDF b t k r n v u * x^n = evalCDF x t b k r v u := by
  by_cases h : test v u 0
  · simp only [rawCDF,evalCDF,if_pos h]
    exact twoPowers _ _ _ _ _
  · simp [rawCDF,evalCDF,h]

theorem radixDifference (v : Vec) :
    ∑ n ∈ range (k+r+1), differenceAt (rawCDF b t k r n) v * x^n =
      differenceAt (evalCDF x t b k r) v := by
  simp only [differenceAt,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [←mul_sum,radixCDF]

theorem radixBin (i : ℕ) :
    ∑ n ∈ range (k+r+1), rawBins t b k r n i * x^n =
    rankBuckets t (differenceAt (evalCDF x t b k r)) i := by
  simp only [rawBins,rankBuckets,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases h : countRank t v=i
  · simp only [if_pos h,radixDifference]
  · simp [h]

#print axioms radixBin
end
end Short2755.Primary.Trio.Track.Block.Flow
