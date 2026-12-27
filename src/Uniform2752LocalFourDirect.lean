import Uniform2752LocalFourTariffs
import Uniform2752LocalFourMono
import Uniform2752LocalFourLedger
import Uniform2754ChainRimOffsetMatrix

/-! Statement and proofs; built by the lead before landing.

LocalFour sections 4 and 6, the assembly. `FourCheck` is `GuideCheck` with either bound: on each
direct row the tariff `Y` prices the first bound `netComputed` or the second `netComputed1`.
`directPriceFour` is `directPrice` for `localFour` (the row cost is the smaller of the two).
`separatedFour` is `separated` for `localFour`, through `localFour26` and `collectBill`, and
`fourPricesLocal` is `fourPrices` for `localFour`: the direct bands by `FourCheck`, the others by
`localFour_bill_le` and the duty bound of the first bound. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}
namespace Cohorts
namespace Offset

def FourCheck (choose : Guide) (i : Fin 3) (n : ℕ) (d : Fin 4)
    (j : Band) (Y : WordPrice) :=
  let u := Event.width i
  ∀ (a : ℕ) (g : Fin n → Status),Well 7 g → ∀ m ∈ first d,∀ r ∈ Wide.available u 7 g,
    0 < transition g u 7 m r → activations g r < 26 →
    ∀ z ∈ Wide.available u 8 (moved 7 g r),activations (moved 7 g r) z < 26 →
      0 < (∏ x,Wide.fee u 8 (moved 7 g r x) (z x)) →
      tag false ∅ (max (max a (activations g r)) (activations (moved 7 g r) z)) = j →
      Tariffs u n d m g (Choice.plain ∘ r) z (choose i n d m g (Choice.plain ∘ r) z)
        (fun v => profile z (moved 7 g r) (lookup g r m Y v)) ∨
      Tariffs1 u n d m g (Choice.plain ∘ r) z (choose i n d m g (Choice.plain ∘ r) z)
        (fun v => profile z (moved 7 g r) (lookup g r m Y v))

theorem directPriceFour (choose : Guide) {j : Band} (direct : j.val < 3) (Y : Tables)
    (cert : ∀ i n, 3 ≤ n → n ≤ 28 → ∀ d, FourCheck choose i n d j (Y i n d)) :
    tableCost (bill (localFour choose) 26 j) ≤ tableCost (directEstimate j Y) := by
  refine matrixBound _ direct Y ?_
  intro i n lo hi d a g h m hm r hr e l z hz v w t
  unfold limitedRow
  rcases cert i n lo hi d a g h m hm r hr e l z hz v w t with s|s
  · exact (min_le_left ..).trans ((min_le_left ..).trans (tariffRow s))
  · exact (min_le_left ..).trans ((min_le_right ..).trans (tariffRow1 s))

end Offset
end Cohorts

theorem separatedFour (choose : Guide) (price : Band → ℚ)
    (receipt : ∀ j,tableCost (bill (localFour choose) 26 j) ≤ price j/10^6) :
    tableCost actualFour ≤ ((∑ j,price j)+123/1000)/10^6 := by
  apply localFour26 choose
  apply (collectBill _ _).trans
  rw [sum_div]
  exact sum_le_sum fun j _ => receipt j

theorem fourPricesLocal (choose : Guide) (Y : Band → Cohorts.Offset.Tables) (p : Band → ℚ)
    (cert : ∀ j : Band,j.val < 3 → ∀ i n,3 ≤ n → n ≤ 28 → ∀ d,
      Cohorts.Offset.FourCheck choose i n d j (Y j i n d))
    (direct : ∀ j : Band,j.val < 3 → tableCost (Cohorts.Offset.directEstimate j (Y j)) ≤ p j/10^6)
    (duty : ∀ j : Band,3 ≤ j.val → tableCost (bill (netComputed choose) 26 j) ≤ p j/10^6) :
    tableCost actualFour ≤ ((∑ j,p j)+123/1000)/10^6 := by
  refine separatedFour choose p ?_
  intro j
  by_cases h : j.val < 3
  · exact (Cohorts.Offset.directPriceFour choose h (Y j) (cert j h)).trans (direct j h)
  exact (localFour_bill_le choose 26 j).trans (duty j (by omega))

#print axioms Cohorts.Offset.directPriceFour
#print axioms separatedFour
#print axioms fourPricesLocal
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
