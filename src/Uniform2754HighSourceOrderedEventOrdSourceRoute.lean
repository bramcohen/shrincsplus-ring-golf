import Uniform2754HighSourceOrderedEventOrdCellBook

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {k : Fin 3} {n j : ℕ} {m : Fin 9} {g : List Tile}

theorem routes_average (hi : j ≤ 25) (small : m.val < 8) (P : RoutePrices j)
    (hn : ∀ g ∈ routesAt k j m, 0 ≤ avg (P g))
    (hp : ∀ g ∈ filtered k n j m, avg (rest k n j g) ≤ avg (P g)) :
    Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n j m ≤
      Load.unitCap k * (classCharge n (m.val+3) * routeTotal k j m P) := by
  apply (all_filtered hi small).trans
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  have hsub : filtered k n j m ⊆ routesAt k j m := routes_subset hi small
  rw [routeTotal,mul_sum]
  have hc : 0 ≤ classCharge n (m.val+3) := by unfold classCharge; positivity
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun g hg _ => mul_nonneg hc (hn g hg)))
  apply sum_le_sum
  intro g hg
  rw [common_charge (mem_filter.mp (hsub hg)).1]
  apply mul_le_mul_of_nonneg_left _ hc
  exact hp g hg

#print axioms routes_average
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
