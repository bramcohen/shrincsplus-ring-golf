import Uniform2754LightContractedGroup
/-!
UNTESTED (not built by the author).

Mask sums as sums over all masks.  The selected masks with a given number of due items are the masks `m` with `d in m`,
the first-payment condition and `(due inc d m).card = r`; `selected_card_sum` rewrites the sum over them as a sum over
all masks with that conjunction as the guard.  This is the form in which the mask sums of `V_r` are evaluated by
enumerating the sixteen masks.  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint

set_option exponentiation.threshold 1500000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000

open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)

open PhysicalSum.ChainRim
namespace WideFinal

theorem selected_card_sum {R : Type*} [AddCommMonoid R] (d : Fin 4) (inc fst : Bool) (r : ℕ) (f : Mask → R) :
    ∑ m ∈ Paired.Duty.selected d inc fst with (Partial.due inc d m).card = r, f m =
      ∑ m : Mask, if (d ∈ m ∧ (fst = false ∨ (Partial.due inc d m).Nonempty) ∧ (Partial.due inc d m).card = r)
        then f m else 0 := by
  unfold Paired.Duty.selected Partial.missing
  rw [Finset.filter_filter, Finset.filter_filter, Finset.sum_filter]
  all_goals (refine sum_congr rfl fun m _ => ?_; simp only [and_assoc])

#print axioms selected_card_sum
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
