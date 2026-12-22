import Uniform2754ChainWarmProofAfterFour
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws


namespace Bulk.WarmTail

/-- Keep the five endpoint witnesses independent of the tail strategy. -/
theorem advanceNine [Fact _root_.Uniform2754.WarmReplay]
    (five : Tight.Witness (2^500) 4 (362714329/10^9))
    (six : Tight.Witness (2^500) 5 (670876215/10^9))
    (seven : Tight.Witness (2^500) 6 (3953141624/10^9))
    (eight : Tight.Witness (2^500) 7 (380841687/10^9))
    (nine : Tight.Witness (2^500) 8 (929459554/10^9)) :
    Funded 9 (936815578798/10^9) := by
  have h5 := afterFour.advance (q := 4) five
  have h6 := h5.advance (q := 5) six
  have h7 := h6.advance (q := 6) seven
  have h8 := h7.advance (q := 7) eight
  have h9 := h8.advance (q := 8) nine
  have cost : (931712105248/10^9 : ℚ) +
      (362714329/10^9 - groupedCaps 4) + (670876215/10^9 - groupedCaps 5) +
      (3953141624/10^9 - groupedCaps 6) + (380841687/10^9 - groupedCaps 7) +
      (929459554/10^9 - groupedCaps 8) = 936815578798/10^9 := by decide +kernel
  rw [cost] at h9
  exact h9

private def reference (i : Fin 28) := if i.val < 9 then 0 else groupedCaps i

private theorem referenceSum : ∑ i, reference i = 930481044555 / 10^9 := by decide +kernel

/-- The remaining nineteen witnesses can come from different policies. -/
theorem retained (prefixOK : Funded 9 (936815578798/10^9))
    (now : Current) {E : LossDeck} (due : Due guide E)
    (price : Fin 28 → ℚ) (zero : ∀ i : Fin 28, i.val < 9 → price i = 0)
    (w : ∀ i : Fin 28, 9 ≤ i.val → Tight.Witness (2^500) i (price i))
    (cap : ∑ i, price i ≤ 952585465757 / 10^9) :
    (∑ i : Fin 26, retainedAt i) ≤ 958920/1000 + dutyPrice E + 123/1000 := by
  have bound := prefixOK now due (fun i => price i - reference i)
    (by
      intro i hi
      rw [zero i (by omega), reference, if_pos (by omega), sub_zero])
    (by
      intro i hi
      rw [reference, if_neg (by omega), add_comm (groupedCaps i), sub_add_cancel]
      exact w i (by omega))
  rw [sum_sub_distrib, referenceSum] at bound
  linarith

#print axioms advanceNine
#print axioms retained

/-- Proposed ceilings, rounded up to one billionth of a micro-G.
The sum check only certifies the budget. Each load still needs a witness. -/
def proposal (i : Fin 28) : ℚ :=
  (([0, 0, 0, 0, 0, 0, 0, 0, 0,
     2562917908, 7066327100, 10413237000, 18407284010, 29841000956,
     42361665578, 53999787463, 63198964327, 73112600187, 78254531544,
     82957252879, 83738306650, 81462563709, 70458554008, 63875645420,
     59540516735, 45655737203, 49728563421, 35944194442] : List ℕ).getD i.val 0 : ℚ) / 10^9

theorem budget : (∑ i, proposal i) + 5815217 / 10^9 = 952585465757 / 10^9 :=
  by decide +kernel

theorem close (prefixOK : Funded 9 (936815578798/10^9))
    (now : Current) {E : LossDeck} (due : Due guide E)
    (w : ∀ i : Fin 28, 9 ≤ i.val → Tight.Witness (2^500) i (proposal i)) :
    (∑ i : Fin 26, retainedAt i) ≤ 958920/1000 + dutyPrice E + 123/1000 :=
  retained prefixOK now due proposal (by decide +kernel) w (by linarith [budget])

#print axioms close
