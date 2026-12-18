import Uniform2754ChainRadiusProofJointShiftLightTotal
import Uniform2754ChainRadiusProofJointShiftLightPrune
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


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







open _root_.AgeWords


open Paired.RapidRank


namespace Later




theorem noDueSmall (R : ℕ) (i : Fin 3) (d : Fin 4) (inc fst : Bool)
    (present : inc=true ∨ fst=true) (w : Window) (E L : ℕ) (hi : w.k+E+L≤3) :
    WideFinal.contracted 5 R i 3 d inc fst w E L = 0 := by
  by_cases lo : 2≤w.k+E+L
  · exact WideFinal.zeroSmallContract R i d inc fst w E L lo hi
  unfold WideFinal.contracted
  dsimp only
  refine sum_eq_zero fun s _ => sum_eq_zero fun m hm => ?_
  have h : (Partial.due inc d m).Nonempty := by
    rcases present with rfl|rfl
    · exact ⟨0,mem_filter.mpr ⟨mem_univ _,by simp⟩⟩
    · exact ((mem_filter.mp hm).2).resolve_left (by decide)
  have hp := Finset.card_pos.mpr h
  have hx : ¬(Partial.due inc d m).card * 2 ≤ E+L := by omega
  simp [WideFinal.weight,eligibleWeight,hx,show E+L≤5 by omega]

theorem noDuePrice (R : ℕ) (i : Fin 3) (d : Fin 4) (inc fst : Bool)
    (present : inc=true ∨ fst=true) (w : Window) :
    fast 5 R i 3 d inc fst w = 0 := by
  apply sum_eq_zero
  intro j _
  unfold rowWeight
  dsimp only
  split
  · rw [noDueSmall _ _ _ _ _ present _ _ _ (by omega),mul_zero]
  · exact zero_mul _

theorem noTicketSmall (D : Books) (R : ℕ) (i : Fin 3) (e t : ℕ) (d : Fin 4) :
    finalTicket D R i 3 e t d 0 = 0 := by
  have h (w : Window) := noDuePrice R i d false true (Or.inr rfl) w
  simp [finalTicket,h]

theorem subtotalZero (D : Books) (H : Thresholds) : subtotal D H 2 0 = 0 := by
  change (if 3 ≤ 2 then (0:ℚ) else
    (∑ i : Fin 3, Load.commonPrice i 2 * (∑ d, Load.unitCap i *
      finalTicket D gridUnit i 3 (H i 2).1 (H i 2).2 d 0)) * 10^6) = 0
  simp [noTicketSmall]

#print axioms subtotalZero
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
