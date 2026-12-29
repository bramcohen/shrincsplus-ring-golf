import RetainMarked2752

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
open PhysicalSum.ChainRim.Duty PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint

def feeAge (q b s A p t k : ℕ) :=
  min q (s+p) + (q-s-b+A-t) - k

theorem recent_eq (q : ℕ) (d : Fin 4) (s r b A p t k j : ℕ)
    (hj : j ≤ q) (hp : j ≤ s+p) :
    (neutral q d s r b A p t j).ctx.recent - k = feeAge q b s A p t k - j := by
  change q-j-(q-s-p) + (q-s-b+A-t) - k = _
  unfold feeAge
  omega

theorem directAge (q : ℕ) (d : Fin 4) (s r b A p t k j A' t' k' : ℕ)
    (m v : Mask) (D : ℕ) (hj : j ≤ q) (hp : j ≤ s+p)
    (he : feeAge q b s A p t k = feeAge q b s A' p t' k') :
    let z := neutral q d s r b A p t j
    let z' := neutral q d s r b A' p t' j
    directRow z q d b m v D k = directRow z' q d b m v D k' ∧
    directRowG r z q d b m v D k = directRowG r z' q d b m v D k' := by
  dsimp only
  have hr := recent_eq q d s r b A p t k j hj hp
  rw [he, ← recent_eq q d s r b A' p t' k' j hj hp] at hr
  constructor
  · simp only [directRow, dotDigit, tailSleep, hr]
    <;> rfl
  · simp only [directRowG, dotDigitG, tailSleep, hr]
    <;> rfl

def priceKey (R q : ℕ) (d : Fin 4) (m : Mask) (r b s p y h D : ℕ) :=
  chosenFees R q d m r b s (h+y) p y true D (min q (s+p) + (q-s-b))

theorem chosenPriceKey (R q : ℕ) (d : Fin 4) (m : Mask) (r b s A p t : ℕ)
    (bit : Bool) (D k : ℕ) :
    chosenFees R q d m r b s A p t bit D k =
      priceKey R q d m r b s p (if bit then t else t-1) (feeAge q b s A p t k) D := by
  let y := if bit then t else t-1
  let h := feeAge q b s A p t k
  let l := min q (s+p) + (q-s-b)
  have he : feeAge q b s A p t k = feeAge q b s (h+y) p y l := by
    unfold feeAge l
    dsimp [h, feeAge]
    omega
  change chosenFees R q d m r b s A p t bit D k =
    chosenFees R q d m r b s (h+y) p y true D l
  by_cases hr : r = 0
  · subst r
    simp only [chosenFees, if_true, basicWords, directTable]
    apply congrArg (fun z => topDiv z R (PhysicalSum.ChainRim.Duty.LatePair.Joint.common (2^500) q))
    refine sum_congr rfl fun v _ => sum_congr rfl fun j hj => ?_
    by_cases hp : j ≤ s+p
    · rw [(directAge q d s 0 b A p t k j (h+y) y l m v D
        (Nat.le_of_lt_succ (mem_range.mp hj)) hp he).1]
      <;> rfl
    · simp only [directRank, if_neg hp, zero_mul]
  · simp only [chosenFees, if_neg hr, groupWords, directTableG, if_true]
    apply congrArg (fun z => topDiv z R (PhysicalSum.ChainRim.Duty.LatePair.Joint.common (2^500) q))
    refine sum_congr rfl fun v _ => sum_congr rfl fun j hj => ?_
    by_cases hp : j ≤ s+p
    · rw [(directAge q d s r b A p t k j (h+y) y l m v D
        (Nat.le_of_lt_succ (mem_range.mp hj)) hp he).2]
      <;> rfl
    · simp only [directRank, if_neg hp, zero_mul]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
