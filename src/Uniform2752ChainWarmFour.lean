import Uniform2754ChainWarmProofQ3
import Uniform2754ChainRadiusProofJointShiftDeck
import Uniform2754ChainBandsPosted
import Uniform2754ChainRimWarmShared

/-! 2,752 version of Uniform2754ChainWarmFour (bramcohen/amine). UNTESTED. The 2,754 sheet numerals 958920/1000 (direct),
117578906/10^6 (terminal), 1076498906/10^6 (total) and 27245148945/10^9 (slack) become parameters `D`, `T`, `S`: theorems
`four_total_at`, `four_total_of_delta_at`. `931674851055/10^9` in `direct_le_grouped` is a property of `groupedCaps`/`groupedTotal`
(main), not a sheet price, and is kept. Imports are all on main. Original text follows. The `four` hypothesis at the natural deck. The posted table at cut 26 is bounded by
the retained band amounts of the shared joint table `Y` and the natural deck (`posted_le_adjusted`),
hence by `directPrice unit Y + dutyPrice (naturalDeck gridUnit)` (`four_at_natural`, no numbers).
The corollaries add the terminal bound and the direct bound as hypotheses: `four_total` takes
`directPrice ≤ 958.920` and `dutyPrice ≤ 117.578906`; `four_total_of_delta` takes the grouped
load witnesses of `afterThree` and a bound on the sum of their slack. `Current` is a hypothesis. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex.Wide Reentry.Partial.Flex.Wide.History2754 Reentry.Partial.Flex.Wide.History2754.Witness
open Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Polynomial _root_.Uniform2754.ChainRimPack
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)

namespace Bulk

theorem posted_le_adjusted {choose : Guide} {Y : Band → Cohorts.Offset.Tables} {E : LossDeck}
    (plain : Direct choose Y) (due : Due choose E) :
    tableCost (posted (netComputed choose) 26) ≤ (∑ j, amount Y E j)/10^6 := by
  refine posted_le_of_bands (price := amount Y E) ?_
  intro j
  by_cases h : j.val < 3
  · refine (Cohorts.Offset.directPrice choose h (Y j) (plain j h)).trans (le_of_eq ?_)
    rw [amount, if_pos h, mul_div_cancel_right₀ _ (by norm_num)]
  · have hj : 3 ≤ j.val := not_lt.mp h
    rw [amount, if_neg h, mul_div_cancel_right₀ _ (by norm_num)]
    exact lossBill _ hj _ (splitLoss due j)

theorem four_at_natural (now : Current) {unit : ℕ} (hu : 0 < unit) :
    tableCost (posted (netComputed guide) 26) ≤
      (directPrice unit (fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d)
        + dutyPrice (Radius.naturalDeck gridUnit))/10^6 := by
  have plain : Direct guide
      (fun _ => fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d) :=
    jointValid now sharedRaw.expand sharedReady
  have post := posted_le_adjusted plain (Radius.naturalChecked (R := gridUnit) (by decide))
  have comb := combinedPrice hu
    (fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d)
    (Radius.naturalDeck gridUnit)
  unfold retainedPrice at comb
  refine post.trans ((div_le_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 10^6)).mpr ?_)
  linarith only [comb]

theorem four_total_at (now : Current) {unit : ℕ} (hu : 0 < unit) {D T : ℚ}
    (direct : directPrice unit
      (fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d) ≤ D)
    (terminal : dutyPrice (Radius.naturalDeck gridUnit) ≤ T) :
    tableCost (posted (netComputed guide) 26) ≤ (D + T)/10^6 :=
  (four_at_natural now hu).trans
    ((div_le_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 10^6)).mpr (by linarith only [direct, terminal]))

/-- The direct price of the shared joint table at `2^500`, from the grouped load witnesses. -/
theorem direct_le_grouped (now : Current) {E : LossDeck} (due : Due guide E)
    (delta : Fin 28 → ℚ) (zero : ∀ i : Fin 28, i.val+1 ≤ 3 → delta i = 0)
    (ok : ∀ i : Fin 28, 4 ≤ i.val+1 → Tight.Witness (2^500) i (groupedCaps i + delta i)) :
    directPrice (2^500)
      (fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d) ≤
      931674851055/10^9 + ∑ i, delta i := by
  have full : ∀ i : Fin 28, 3 ≤ i.val+1 → Tight.Witness (2^500) i (groupedCaps i + delta i) := by
    intro i hi
    by_cases c : i.val+1 ≤ 3
    · rw [zero i c, add_zero]
      have z : i = 2 := by apply Fin.ext; change i.val = 2; omega
      subst i
      exact loadThree
    exact ok i (by omega)
  obtain ⟨keep, h⟩ := glue (y := fun i => groupedCaps i + delta i) full
  have hu : 0 < (2:ℕ)^500 := by positivity
  refine (planLimit hu (covers hu keep)).trans ?_
  rw [total, ← groupedTotal, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases c : i.val+1 ≤ 2
  · simp only [charge, planRate, if_pos c, mul_zero, sum_const_zero, zero_mul, zero i (by omega),
      add_zero]
    unfold groupedCaps
    positivity
  exact h i (by omega)

theorem four_total_of_delta_at (now : Current) (delta : Fin 28 → ℚ) {S T : ℚ}
    (zero : ∀ i : Fin 28, i.val+1 ≤ 3 → delta i = 0)
    (ok : ∀ i : Fin 28, 4 ≤ i.val+1 → Tight.Witness (2^500) i (groupedCaps i + delta i))
    (slack : ∑ i, delta i ≤ S)
    (terminal : dutyPrice (Radius.naturalDeck gridUnit) ≤ T) :
    tableCost (posted (netComputed guide) 26) ≤ (931674851055/10^9 + S + T)/10^6 :=
  four_total_at now (by positivity : 0 < (2:ℕ)^500)
    ((direct_le_grouped now (Radius.naturalChecked (R := gridUnit) (by decide)) delta zero ok).trans
      (by linarith only [slack])) terminal

#print axioms posted_le_adjusted
#print axioms four_at_natural
#print axioms four_total_at
#print axioms direct_le_grouped
#print axioms four_total_of_delta_at
end Bulk
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
