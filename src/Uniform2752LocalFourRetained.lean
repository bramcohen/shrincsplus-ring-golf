import Uniform2752LocalFourDirect
import Uniform2754ChainRimWarmSweep

/-! Statement and proofs; built by the lead before landing.

LocalFour section 6: the retained sum for the smaller of the two row bounds. `FourDirect` is `Direct`
with `FourCheck` (each direct row is priced by the tariff of one bound at the same table `Y`),
`retainedFour` is `retained` for it: `∑ retainedAt ≤ retainedPrice Y E`, through `fourPricesLocal` and
`retained_exact`, with the same duty condition `Due` on the first bound. `signedFour` is `signed`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000

def FourDirect (choose : Guide) (Y : Band → Offset.Tables) :=
  ∀ j : Band,j.val < 3 → ∀ i n,3 ≤ n → n ≤ 28 → ∀ d,Offset.FourCheck choose i n d j (Y j i n d)

theorem retainedFour {choose : Guide} {Y : Band → Offset.Tables} {E : LossDeck}
    (plain : FourDirect choose Y) (due : Due choose E) :
    (∑ i : Fin 26, retainedAt i) ≤ retainedPrice Y E := by
  have bound : tableCost actualFour ≤ retainedPrice Y E / 10^6 := by
    refine fourPricesLocal choose Y (amount Y E) plain ?_ ?_
    · intro j hj
      rw [amount,if_pos hj,mul_div_cancel_right₀ _ (by norm_num)]
    intro j hj
    rw [amount,if_neg (not_lt.mpr hj),mul_div_cancel_right₀ _ (by norm_num)]
    exact lossBill _ hj _ (splitLoss due j)
  rw [retained_exact] at bound
  exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 10^6)).mp bound

theorem signedFour {choose : Guide} {Y : Band → Offset.Tables} {E : LossDeck}
    (plain : FourDirect choose Y) (due : Due choose E) {d1 : ℚ}
    (pay : d1 + retainedPrice Y E + (∑ j ∈ outsideFour, outsideDelta j) ≤ 40002297285/10^7) :
    d1 + (∑ i : Fin 26, retainedAt i) + (∑ j ∈ outsideFour, outsideDelta j) ≤ 40002297285/10^7 :=
  (add_le_add_left (add_le_add_right (retainedFour plain due) d1) _).trans pay

#print axioms retainedFour
#print axioms signedFour
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted
