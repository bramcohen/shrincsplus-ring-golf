import RetainFeeNumerator2752
import RetainLanePriceProof2752
import Uniform2754ChainRadiusProofJointShiftLightRow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

open Reentry.Partial Reentry.Partial.Flex
open PhysicalSum.ChainRim.Duty.LatePair.Joint
namespace Terminal
open WideFinal
open RetainPacked2752 (triangle asleep descend fact rowNumerator feeCalc)

private theorem pairSample (k : ℕ) (f : ℕ → ℕ) (j len : ℕ) :
    let row := RetainPacked2752.sample f j (len+1)
    row.zipWith (fun x y => 2048*x + (if k=0 then 1 else 8)*y) row.tail =
      RetainPacked2752.sample (fun i => 2048*f i + (if k=0 then 1 else 8)*f (i+1)) j len := by
  induction len generalizing j with
  | zero => rfl
  | succ n ih =>
    exact congrArg (List.cons (2048*f j + (if k=0 then 1 else 8)*f (j+1))) (ih (j+1))

theorem triangle_eq (f : ℕ → ℕ) (i n k len : ℕ) :
    triangle f i n k len = RetainPacked2752.sample (sleepy f n k) i len := by
  induction n generalizing k len with
  | zero => rfl
  | succ n ih =>
    rw [triangle, ih]
    exact pairSample k (sleepy f n (k-1)) i len

theorem asleep_eq (f : ℕ → ℕ) (n k i : ℕ) : asleep f n k i = sleepy f n k i := by
  rw [asleep, triangle_eq]
  <;> rfl

theorem descend_eq (n a : ℕ) : descend n a = n.descFactorial a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [descend, ih, Nat.descFactorial_succ]

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, ih, Nat.factorial_succ]

def groups (q : ℕ) : RetainPacked2752.Groups :=
  fun d m r b s p y D j a i =>
    joinedGroup r q d b (neutral q d s r b 0 p 0 j).limit (LightMaskList.maskOf m) D i a
      (fun v => directRank (2^500) s v p y j)

theorem reducedRecent (q : ℕ) (d : Fin 4) (s r b p y h j : ℕ)
    (hj : j ≤ min q (s+p)) :
    (neutral q d s r b (h+y) p y j).ctx.recent - (min q (s+p) + (q-s-b)) = h-j := by
  rw [recent_eq _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
  unfold feeAge
  omega

theorem rowNumerator_eq (q : ℕ) (d : Fin 4) (m r b s p y h D j : ℕ)
    (hj : j ≤ min q (s+p)) :
    rowNumerator q (q-s-p-(b-p)) h D j (bare j) (groups q d m r b s p y D j) =
      joinedRow r (neutral q d s r b (h+y) p y j) q d b (LightMaskList.maskOf m) D
        (min q (s+p) + (q-s-b)) (fun v => directRank (2^500) s v p y j) := by
  simp only [rowNumerator, packedAdd, addRange_eq, fact_eq, descend_eq, asleep_eq,
    joinedRow, sumTo_eq, tailSleep, reducedRecent q d s r b p y h j hj]
  <;> rfl

theorem feeCalc_eq (q : ℕ) : feeCalc q bare (groups q) = tariff q := by
  funext d m r b s p y h D
  let l := LightMaskList.maskOf m
  let k := min q (s+p) + (q-s-b)
  let v := fun j => rowNumerator q (q-s-p-(b-p)) h D j (bare j) (groups q d m r b s p y D j)
  have val : RetainPacked2752.add v (min q (s+p)+1) =
      if r = 0 then directTable (2^500) q d l s b (h+y) p y true D k
      else directTableG r (2^500) q d l s b (h+y) p y true D k := by
    rw [packedAdd, addRange_eq]
    have row (j : ℕ) (hj : j ∈ range (min q (s+p)+1)) :=
      rowNumerator_eq q d m r b s p y h D j (Nat.le_of_lt_succ (mem_range.mp hj))
    rw [sum_congr rfl row]
    simp only [joinedRowEq]
    rw [sum_comm]
    by_cases hr : r = 0
    · subst r
      simp only [if_true, directTable]
      refine sum_congr rfl fun z _ => sum_subset (range_mono (by omega)) ?_
      intro j hj out
      simp only [mem_range] at hj out
      rw [directRank, if_neg (by omega), zero_mul]
    · simp only [if_neg hr, directTableG, if_true]
      refine sum_congr rfl fun z _ => sum_subset (range_mono (by omega)) ?_
      intro j hj out
      simp only [mem_range] at hj out
      rw [directRank, if_neg (by omega), zero_mul]
  change topDiv (RetainPacked2752.add v (min q (s+p)+1)) gridUnit
    (PhysicalSum.ChainRim.Duty.LatePair.Joint.common (2^500) q) =
      chosenFees gridUnit q d l r b s (h+y) p y true D k
  rw [val, chosenFees]
  split <;> rfl

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
