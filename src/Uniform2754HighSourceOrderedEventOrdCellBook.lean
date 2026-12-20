import Uniform2754HighSourceOrderedEventOrdCellCoordinate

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

structure RouteBook (n j : ℕ) where
  scale : ℚ
  data : (g : List Tile) → Bits (windowSize j g) → Coordinate n

namespace RouteBook
variable (B : RouteBook n j) (k : Fin 3) (m : Fin 9)

def price : RoutePrices j := fun g b => B.scale * (B.data g b).T.amount k n

structure Numeric (count : ℕ) (v : ℚ) : Prop where
  scale_nn : 0 ≤ B.scale
  rows : ∀ g ∈ routesAt k j m, ∀ b, (B.data g b).Numeric k m
  total : routeTotal k j m (B.price k) ≤ count * (B.scale * v)

structure Realization : Prop where
  project : ∀ g ∈ filtered k n j m,
    byWindow k (j+1) (windowSize j g) (rest k n j g) (fun b => B.scale * (B.data g b).cost k)
  step : ∀ g ∈ filtered k n j m, ∀ b, (B.data g b).Realization k m

theorem entry {count : ℕ} {v ceiling : ℚ} (hi : j ≤ 25) (small : m.val < 8)
    (hn : B.Numeric k m count v) (hp : B.Realization k m)
    (hc : classCharge n (m.val+3) * (count * (B.scale * v)) ≤ ceiling) :
    Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n j m ≤
      Load.unitCap k * ceiling := by
  have hsub : filtered k n j m ⊆ routesAt k j m := routes_subset hi small
  apply le_trans (routes_bound hi small (B.price k) ?_ ?_)
  · apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
    exact (mul_le_mul_of_nonneg_left hn.total
      (by unfold classCharge; positivity : 0 ≤ classCharge n (m.val+3))).trans hc
  · intro g hg
    unfold avg
    exact div_nonneg (sum_nonneg fun b _ =>
      mul_nonneg hn.scale_nn (hn.rows g hg b).nonneg) (Nat.cast_nonneg _)
  intro g hg b
  apply (hp.project g hg b).trans
  apply avgMono
  intro x
  split
  · exact mul_le_mul_of_nonneg_left
      ((B.data g b).bound k m (hp.step g hg b) (hn.rows g (hsub hg) b)) hn.scale_nn
  exact le_rfl

#print axioms entry
end RouteBook
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
