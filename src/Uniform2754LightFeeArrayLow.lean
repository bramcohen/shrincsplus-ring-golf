import Uniform2754LightGroupFees

/-! UNTESTED. Exact low-rank fee from numeric lookups. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Reuse WideFinal
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FeeArrays
variable {F : FeeArrays} {q : ℕ} {d : Fin 4} {m : Mask} {r b s p y D : ℕ}

/-- The expensive mask lookup is skipped at zero sleep weight.
For rank below six the common power is independent of a and j. -/
def low (F : FeeArrays) (q b s D gap c : ℕ) :=
  _root_.Uniform2754.LightCost.sumTo (fun a =>
    let n := q-c-(D+a)
    let mass := D.factorial * (q-s-b).descFactorial a
    _root_.Uniform2754.LightCost.sumTo (fun j => lanePay (F.sleep c n (n-gap) j)
      (fun _ => F.dot j a (fun v => F.rank v c) * mass)) (D+a+1))
    (q-s-b+1) * 2048^(3*q+c)

theorem Valid.low_eq (ok : F.Valid q d m r b s p y D)
    (hs : s+b ≤ q) (hd : p+D ≤ b) (gap c : ℕ) (hc : c < min 6 (s+p+1)) :
    F.low q b s D gap c =
      coreRow r q d m b s p D gap c (fun v => directRank (2^500) s v p y c) := by
  have small : c < 6 := by omega
  have rank : c ≤ s+p := by omega
  simp only [low, lightSumTo_eq, coreRow, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  have room : D+a ≤ q-c := by omega
  let W := fun v => directRank (2^500) s v p y c
  trans ∑ j ∈ range (D+a+1), joinedGroup r q d b (laneLimit q (s+p)) m D j a W *
    (D.factorial * (q-s-b).descFactorial a) * laneCore q gap (D+a) c j
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [lanePay_eq, ok.sleep c hc (q-c-(D+a)) (by omega) (q-c-(D+a)-gap) (by omega) j (by omega),
      ok.dot_eq a j (by omega) (by omega) (fun v => F.rank v c) W (fun v hv => ok.rank v hv c rank),
      laneCore, if_neg (not_le.mpr small)]
    ac_rfl
  · refine sum_subset (range_mono (by omega)) fun j hj hn => ?_
    rw [mem_range] at hn
    rw [beyond q d m r b (laneLimit q (s+p)) D j a _ (by omega), zero_mul, zero_mul]

#print axioms Valid.low_eq
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
