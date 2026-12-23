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
      (fun v => _root_.Uniform2754.LightCost.sumTo (fun j => directRank (2^500) s v p y (6+j)) (s+p+1-6))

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
  let v := _root_.Uniform2754.LightCost.sumTo (fun c => lowFees q G c d m b s p y D gap) (min 6 (s+p+1)) +
    tailFees q G d m b s p y D
  v * R + if v = 0 then 0 else feeDen q

theorem indexedFee_eq (R q : ℕ) (G : GroupCache) (d : Fin 4) (b s k p y D gap : ℕ) :
    indexedFee R q G d b s k p y D gap =
      rankFeeTable R q (lowFees q G) (tailFees q G) d (LightMaskList.maskOf k) b s p y D gap := by
  simp only [indexedFee, rankFeeTable, lightSumTo_eq]

#print axioms cache_fees
#print axioms indexedFee_eq

open Bands.Cohorts.ChainRim.Adjusted.Tight

/-- Numeric fee tables at fixed q, d, mask, r, b, s, p, y and D.
All gaps use the same three lookups. -/
structure FeeArrays where
  rank : ℕ → ℕ → ℕ
  group : ℕ → ℕ → ℕ → ℕ
  sleep : ℕ → ℕ → ℕ → ℕ → ℕ

namespace FeeArrays

structure Valid (F : FeeArrays) (q : ℕ) (d : Fin 4) (m : Mask) (r b s p y D : ℕ) : Prop where
  rank : ∀ v < 16, ∀ c ≤ s+p,
    F.rank v c = directRank (2^500) s (LightMaskList.maskOf v) p y c
  group : ∀ v < 16, ∀ a ≤ q-s-b, ∀ j ≤ D+a,
    F.group v j a =
      if r = 0 then integerGroup q d b (laneLimit q (s+p)) m (LightMaskList.maskOf v) D j a
      else integerGroupG r q d b (laneLimit q (s+p)) m (LightMaskList.maskOf v) D j a
  sleep : ∀ c < min 6 (s+p+1), ∀ n ≤ q-c, ∀ k ≤ n, ∀ j ≤ q-c-n,
    F.sleep c n k j = sleepy (bare c) n k j

def dot (F : FeeArrays) (j a : ℕ) (w : ℕ → ℕ) :=
  _root_.Uniform2754.LightCost.sumTo (fun v => lanePay (w v) (fun _ => F.group v j a)) 16

variable {F : FeeArrays} {q : ℕ} {d : Fin 4} {m : Mask} {r b s p y D : ℕ}

theorem Valid.dot_eq (ok : F.Valid q d m r b s p y D) (a j : ℕ)
    (ha : a ≤ q-s-b) (hj : j ≤ D+a) (w : ℕ → ℕ) (W : Mask → ℕ)
    (hw : ∀ v < 16, w v = W (LightMaskList.maskOf v)) :
    F.dot j a w = joinedGroup r q d b (laneLimit q (s+p)) m D j a W := by
  rw [dot, lightSumTo_eq, joinedGroupEq, LightMaskList.sum_masks]
  refine sum_congr rfl fun v hv => ?_
  rw [mem_range] at hv
  rw [lanePay_eq, hw v hv, ok.group v hv a ha j hj]

theorem beyond (q : ℕ) (d : Fin 4) (m : Mask) (r b lim D j a : ℕ)
    (w : Mask → ℕ) (high : D+a < j) : joinedGroup r q d b lim m D j a w = 0 := by
  rw [joinedGroupEq]
  refine sum_eq_zero fun v _ => ?_
  have shifted : integerGroupG r q d b lim m v D j a = 0 := by
    simp only [integerGroupG, sparseCell, loopEq]
    refine sum_eq_zero fun B _ => sum_eq_zero fun z _ => sum_eq_zero fun x _ =>
      sum_eq_zero fun h hh => ?_
    rw [mem_range] at hh
    split
    · omega
    · rfl
  simp only [shifted, narrowGroup q d b lim m v D j a high, ite_self, mul_zero]

#print axioms Valid.dot_eq
#print axioms beyond

/-- All ranks at least six have the same sleep factor. Only
column zero contributes. The rank sum is independent of a. -/
def tail (F : FeeArrays) (s p v : ℕ) :=
  _root_.Uniform2754.LightCost.sumTo (fun j => F.rank v (6+j)) (s+p+1-6)

def high (F : FeeArrays) (q b s p D : ℕ) :=
  if s+p < 6 then 0 else
    _root_.Uniform2754.LightCost.sumTo (fun a => F.dot 0 a (F.tail s p) * (D.factorial * (q-s-b).descFactorial a) *
      (denominator 0 * 2048^(4*q-(D+a)))) (q-s-b+1)

theorem Valid.tail_eq (ok : F.Valid q d m r b s p y D) (v : ℕ) (hv : v < 16) :
    F.tail s p v = ∑ c ∈ Ico 6 (s+p+1), directRank (2^500) s (LightMaskList.maskOf v) p y c := by
  rw [tail, lightSumTo_eq, sum_Ico_eq_sum_range]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  exact ok.rank v hv (6+j) (by omega)

theorem Valid.high_eq (ok : F.Valid q d m r b s p y D) :
    F.high q b s p D = highRow r q d m b s p D
      (fun v => ∑ c ∈ Ico 6 (s+p+1), directRank (2^500) s v p y c) := by
  unfold high
  split
  · rename_i small
    have empty : Ico 6 (s+p+1) = ∅ := by
      ext j
      simp <;> omega
    simp [empty, highRow, joinedGroupEq]
  · rw [lightSumTo_eq, highRow]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    rw [ok.dot_eq a 0 (by omega) (Nat.zero_le _) (F.tail s p)
      (fun v => ∑ c ∈ Ico 6 (s+p+1), directRank (2^500) s v p y c) ok.tail_eq]

#print axioms Valid.high_eq
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
