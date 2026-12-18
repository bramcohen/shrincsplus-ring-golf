import FlowInterpolate
namespace Short2755.Primary.Trio.Track.Sibling
open Block Block.Flow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable (x : ℚ) (t : Fin 14) (b : Bool) (q k r : ℕ)
def evalCDF (v : Vec) (u : Signs) :=
  if Block.test v u 0 then
    evalRate x (Block.scaled (units t) (slotPair b t v u .present))^k *
    evalRate x (Block.scaled (units t*1024) (slotPair b t v u .start))^r *
    evalRate x (slotPair b t v u .idle)^(q-k-r)
  else 0

theorem radixCDF (v : Vec) (u : Signs) :
    ∑ n ∈ range (k+r+(q-k-r)+1), rawCDF b t q k r n v u * x^n = evalCDF x t b q k r v u := by
  by_cases h : Block.test v u 0
  · simp only [rawCDF,evalCDF,if_pos h]
    simpa only [List.length_append,List.length_replicate,List.map_append,List.map_replicate,
      List.prod_append,List.prod_replicate] using evalPoly x
        (List.replicate k (Block.scaled (units t) (slotPair b t v u .present)) ++
         List.replicate r (Block.scaled (units t*1024) (slotPair b t v u .start)) ++
         List.replicate (q-k-r) (slotPair b t v u .idle))
  · simp [rawCDF,evalCDF,h]

theorem radixDifference (v : Vec) :
    ∑ n ∈ range (k+r+(q-k-r)+1), differenceAt (rawCDF b t q k r n) v * x^n =
      differenceAt (evalCDF x t b q k r) v := by
  simp only [differenceAt,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [←mul_sum,radixCDF]

theorem radixBin (i : ℕ) :
    ∑ n ∈ range (k+r+(q-k-r)+1), rawBins b t q k r n i * x^n =
    rankBuckets t (differenceAt (evalCDF x t b q k r)) i := by
  simp only [rawBins,rankBuckets,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases h : countRank t v=i
  · simp only [if_pos h,radixDifference]
  · simp [h]


theorem certifyCounts (i : ℕ) (a : ℕ → ℤ) (hk : k+r≤q)
    (h : ∀ x : Fin (q+1), (∑ n ∈ range (q+1), (a n:ℚ) * (x.val:ℚ)^n) =
      rankBuckets t (differenceAt (evalCDF x.val t b q k r)) i)
    (n : ℕ) (hn : n≤k+r) : (a n:ℚ) = rawBins b t q k r n i := by
  apply Block.Flow.interpolate q (fun j => a j) (fun j => rawBins b t q k r j i) _ n (hn.trans hk)
  intro y
  rw [h]
  have eq := radixBin y.val t b q k r i
  rw [show k+r+(q-k-r)=q by omega] at eq
  exact eq.symm

#print axioms certifyCounts
end
end Short2755.Primary.Trio.Track.Sibling
