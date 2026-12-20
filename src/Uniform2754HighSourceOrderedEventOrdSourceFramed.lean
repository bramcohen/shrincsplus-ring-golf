import Uniform2754HighSourceOrderedEventOrdSourceFibre
import Uniform2754HighSourceOrderedEventOrdSourceRoute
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

namespace RouteBook
variable (B : RouteBook n j) (k : Fin 3) (m : Fin 9)

structure Framed : Prop where
  project : ∀ g ∈ filtered k n j m,
    Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.byTurn k j (windowSize j g) (rest k n j g) (fun b => B.scale * (B.data g b).cost k)
  step : ∀ g ∈ filtered k n j m, ∀ b, (B.data g b).Realization k m

theorem framed_entry {count : ℕ} {v ceiling : ℚ} (hi : j ≤ 25) (small : m.val < 8)
    (hn : B.Numeric k m count v) (hp : B.Framed k m)
    (hc : classCharge n (m.val+3) * (count * (B.scale * v)) ≤ ceiling) :
    Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n j m ≤
      Load.unitCap k * ceiling := by
  have hsub : filtered k n j m ⊆ routesAt k j m := routes_subset hi small
  apply le_trans (routes_average hi small (B.price k) ?_ ?_)
  · apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
    exact (mul_le_mul_of_nonneg_left hn.total
      (by unfold classCharge; positivity : 0 ≤ classCharge n (m.val+3))).trans hc
  · intro g hg
    unfold avg
    exact div_nonneg (sum_nonneg fun b _ =>
      mul_nonneg hn.scale_nn (hn.rows g hg b).nonneg) (Nat.cast_nonneg _)
  intro g hg
  apply ((hp.project g hg).bound (by unfold windowSize; omega)).trans
  exact avgMono fun b => mul_le_mul_of_nonneg_left
    ((B.data g b).bound k m (hp.step g hg b) (hn.rows g (hsub hg) b)) hn.scale_nn

#print axioms framed_entry
end RouteBook
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
