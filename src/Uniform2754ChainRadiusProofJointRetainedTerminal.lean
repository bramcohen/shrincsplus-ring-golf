import Uniform2754ChainRadiusProofJointShiftJoined
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
noncomputable section
set_option maxHeartbeats 950000

/-- UNTESTED. The retained estimate from a warm bound and the natural terminal bound. `warm` is any
bound of the form `w + dutyPrice E` valid for every checked deck `E` (the warm value `w` is a
parameter); `terminal` and `room` bound the duty price of the natural deck by the integer cap sum
and `117578906000`, and `naturalChecked` supplies the deck. -/
theorem retained_of_natural_terminal (w : ℚ)
    (warm : ∀ {E : LossDeck}, Due PhysicalSum.ChainRim.guide E →
      (∑ i : Fin 26, retainedAt i) ≤ w + dutyPrice E + 123/1000)
    {cap : Fin 28 → ℕ}
    (terminal : dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, cap t : ℕ) : ℚ) / 10^9)
    (room : (∑ t, cap t) ≤ 117578906000) :
    (∑ i : Fin 26, retainedAt i) ≤ w + 117578906/10^6 + 123/1000 := by
  have h : ((∑ t, cap t : ℕ) : ℚ) ≤ 117578906000 := by exact_mod_cast room
  have paid : dutyPrice (naturalDeck gridUnit) ≤ 117578906/10^6 := by
    refine terminal.trans ?_
    linarith
  exact (warm (naturalChecked (R := gridUnit) (by decide))).trans
    (add_le_add (add_le_add le_rfl paid) le_rfl)

#print axioms retained_of_natural_terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
