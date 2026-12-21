import Uniform2754LightSelectedSum
import Uniform2754T2Sources
/-!
UNTESTED (not built by the author).

`V_r` of the T2 sources file as a finite sum over the sixteen masks: `V_r_masks` replaces the sum over the selected
masks with `(due inc d m).card = r` by the sum over all masks with a guard (`selected_card_sum`), and `tariff_masks`
sums that over `r < 5`, the tariff numerator of the digit rows.  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1500000

namespace Sources

theorem V_r_masks (R : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (E L r : ℕ) :
    V_r R i q inc fst w E L r =
      ∑ d : Fin 4, ∑ s ∈ range (populationSize w.k (fun t : Bool => if t then L else E) + 1),
        ∑ m : Mask,
          if (d ∈ m ∧ (fst = false ∨ (Partial.due inc d m).Nonempty) ∧ (Partial.due inc d m).card = r) then
            WideFinal.weight 5 (Event.width i) w.k (fun t : Bool => if t then L else E) q
              (q - (WideFinal.advance w E L).k) (E+L) s (Partial.due inc d m) m *
              cachedUpper R q d (WideFinal.advance w E L) s m r
          else 0 := by
  unfold V_r
  refine sum_congr rfl fun d _ => sum_congr rfl fun s _ => ?_
  exact WideFinal.selected_card_sum d inc fst r _

theorem tariff_masks (R : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (E L : ℕ) :
    ∑ r ∈ range 5, V_r R i q inc fst w E L r =
      ∑ r ∈ range 5, ∑ d : Fin 4,
        ∑ s ∈ range (populationSize w.k (fun t : Bool => if t then L else E) + 1),
          ∑ m : Mask,
            if (d ∈ m ∧ (fst = false ∨ (Partial.due inc d m).Nonempty) ∧ (Partial.due inc d m).card = r) then
              WideFinal.weight 5 (Event.width i) w.k (fun t : Bool => if t then L else E) q
                (q - (WideFinal.advance w E L).k) (E+L) s (Partial.due inc d m) m *
                cachedUpper R q d (WideFinal.advance w E L) s m r
            else 0 :=
  sum_congr rfl fun r _ => V_r_masks R i q inc fst w E L r

#print axioms V_r_masks
#print axioms tariff_masks
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
