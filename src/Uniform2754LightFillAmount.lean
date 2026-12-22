import Uniform2754LightTailSelection
import Uniform2754LightPairedAmount

/-! UNTESTED. The marked start has two binary inherited labels. Its prefix
calculation cannot read any of the omitted arrival pairs. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

theorem pairedAmount_fill (u b q : ℕ) (T W : WeightTable)
    (ordinary : Window → ℕ) (wild : ℕ → ℕ) :
    pairedAmount u b q (fillArrival u b q (tailLimit b) T) W ordinary wild =
      pairedAmount u b q T W ordinary wild := by
  unfold pairedAmount prefixAmount
  rw [← sum_allMarked_amountAt, ← sum_allMarked_amountAt]
  refine sum_congr rfl fun s hs => ?_
  let w := Paired.Duty.start s
  let n := ordinary w + wild w.k
  have h := (mem_image_start q _).mp (mem_image_of_mem Paired.Duty.start hs)
  have same := marked_fill u b q T w (Nat.lt_succ_of_le h.2.2.1)
    (Nat.lt_succ_of_le h.2.2.2.1)
  change (if n == 0 then 0 else n * pairedPass u b q (fillArrival u b q (tailLimit b) T) W w) =
    (if n == 0 then 0 else n * pairedPass u b q T W w)
  simp only [pairedPass, same]

theorem tableAmount_fill (u b q : ℕ) (p : Menu) (T : WeightTable)
    (ordinary : Window → ℕ) (wild : ℕ → ℕ) :
    tableAmount u b q p (fillArrival u b q (tailLimit b) T) ordinary wild =
      tableAmount u b q p T ordinary wild := by
  unfold tableAmount prefixAmount
  rw [← sum_allMarked_amountAt, ← sum_allMarked_amountAt]
  refine sum_congr rfl fun s hs => ?_
  let w := Paired.Duty.start s
  let n := ordinary w + wild w.k
  have h := (mem_image_start q _).mp (mem_image_of_mem Paired.Duty.start hs)
  have same := marked_fill u b q T w (Nat.lt_succ_of_le h.2.2.1)
    (Nat.lt_succ_of_le h.2.2.2.1)
  change (if n == 0 then 0 else n * tablePass u b q p false false w (fillArrival u b q (tailLimit b) T (firstZero w))) =
    (if n == 0 then 0 else n * tablePass u b q p false false w (T (firstZero w)))
  rw [same]

#print axioms tableAmount_fill
#print axioms pairedAmount_fill
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
