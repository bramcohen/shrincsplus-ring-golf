import Uniform2754LightSparseGroup
import Uniform2754LightRankFeeTable

/-! UNTESTED. A cache depends on the lane limit, not the rank,
the gap or the rank argument. Sum the high ranks before the mask dot. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Reuse WideFinal
open _root_.Uniform2754.LightCost (sumTo)
noncomputable section
set_option maxHeartbeats 2800000

abbrev GroupCache := Fin 4 → Mask → ℕ → ℕ → GroupDigits

def CacheBound (q : ℕ) (inc : Bool) (G : GroupCache) : Prop :=
  ∀ (d : Fin 4) (m : Mask), d ∈ m → ∀ b n, b ≤ q → n ≤ q →
    GroupDigitsBound (Partial.due inc d m).card q d b (laneLimit q n) m (G d m b (laneLimit q n))

def lowFees (q : ℕ) (G : GroupCache) (c : ℕ) : FeeTable :=
  fun d m b s p y D gap =>
    sparseLow (G d m b (laneLimit q (s+p))) q b s D gap c
      (fun v => directRank (2^500) s v p y c)

def tailFees (q : ℕ) (G : GroupCache) : RankTailTable :=
  fun d m b s p y D =>
    sparseHigh (G d m b (laneLimit q (s+p))) q b s D
      (fun v => sumTo (fun j => directRank (2^500) s v p y (6+j)) (s+p+1-6))

theorem cache_fees (R q : ℕ) (inc : Bool) (G : GroupCache) (ok : CacheBound q inc G) :
    FeeTableBound R q inc (rankFeeTable R q (lowFees q G) (tailFees q G)) := by
  apply feeTableBound_of_ranks
  · intro d m hd b s hs p y D gap hp hy fit c hc
    exact coreRow_le_sparse s p D gap c _
      (ok d m hd b (s+p) (by omega) (by omega)) hs (by omega)
  · intro d m hd b s hs p y D hp hy fit
    simp only [tailFees, lightSumTo_eq, sum_Ico_eq_sum_range]
    exact highRow_le_sparse s p D _
      (ok d m hd b (s+p) (by omega) (by omega)) hs (by omega)

def indexedFee (R q : ℕ) (G : GroupCache) (d : Fin 4) (b s k p y D gap : ℕ) :=
  let m := LightMaskList.maskOf k
  let v := sumTo (fun c => lowFees q G c d m b s p y D gap) (min 6 (s+p+1)) +
    tailFees q G d m b s p y D
  v * R + if v = 0 then 0 else feeDen q

theorem indexedFee_eq (R q : ℕ) (G : GroupCache) (d : Fin 4) (b s k p y D gap : ℕ) :
    indexedFee R q G d b s k p y D gap =
      rankFeeTable R q (lowFees q G) (tailFees q G) d (LightMaskList.maskOf k) b s p y D gap := by
  simp only [indexedFee, rankFeeTable, lightSumTo_eq]

#print axioms cache_fees
#print axioms indexedFee_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
