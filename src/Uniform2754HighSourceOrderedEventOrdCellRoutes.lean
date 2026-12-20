import Uniform2754HighSourceOrderedEventOrdCellSum
import Uniform2754ChainOrderedProofLateCharge
import Uniform2754ChainOrderedProofLateSlice
import Uniform2754ChainOrderedProofSideRates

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

def routesAt (k : Fin 3) (j : ℕ) (m : Fin 9) :=
  (templates 11 (m.val+3)).filter (fun g => ∀ z ∈ g, Return.floor k j ≤ z.1)

theorem routes_subset (hi : j ≤ 25) (small : m.val < 8) :
    filtered k n j m ⊆ routesAt k j m := by
  intro g h
  obtain ⟨hg,_,hf⟩ := mem_filter.mp h
  have hs : Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.span j = 11 :=
    min_eq_left (by omega)
  rw [Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.choices,
      if_pos small,hs] at hg
  exact mem_filter.mpr ⟨hg,hf⟩

abbrev RoutePrices (j : ℕ) := (g : List Tile) → Bits (windowSize j g) → ℚ

def routeTotal (k : Fin 3) (j : ℕ) (m : Fin 9) (P : RoutePrices j) :=
  ∑ g ∈ routesAt k j m, avg (P g)

theorem routes_bound (hi : j ≤ 25) (small : m.val < 8) (P : RoutePrices j)
    (hn : ∀ g ∈ routesAt k j m, 0 ≤ avg (P g))
    (hp : ∀ g ∈ filtered k n j m, byWindow k (j+1) (windowSize j g) (rest k n j g) (P g)) :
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
  exact window_bound (by unfold windowSize; omega) (hp g hg)

#print axioms routes_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
