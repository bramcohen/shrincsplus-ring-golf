import Uniform2754ChainLateProofDpActionBound
import Uniform2754ChainLateProofDpDailyReduction
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

variable (coarse : Bool)

theorem priced_daily (price : List ℕ → List ℕ → ℕ → Bool → ℚ)
    (hp : ∀ l d t last, 0 ≤ price l d t last)
    (prices : ∀ A : ℕ → Finset (Fin n), (∀ u > j, A u = ∅) → Prices j A price)
    (long : 12 ≤ j) (hj : j < 44) :
    DailyCover k p coarse price n j := by
  refine daily_of_early k p coarse price long hj hp prices ?_
  intro t ht b
  let V := remaining k p coarse price n j
  have nn : ∀ u h, 0 ≤ V u h :=
    value_nn _ _ _ _ _ _ _ _ (point_nn _) hp
  refine contract_of_quote k p coarse (pointRate (Event.width k)) price V t b ht
    (point_nn _) (point_mono _) hp nn (value_next _ _ _ _ _ _ _ _ ht) ?_
  exact cover_routes k p coarse ⟨t,ht⟩ b _ price hp prices hj V nn (point_nn _)
    (route_bound k p coarse ⟨t,ht⟩ b hj)

theorem priced_mass (price : List ℕ → List ℕ → ℕ → Bool → ℚ)
    (hp : ∀ l d t last, 0 ≤ price l d t last)
    (prices : ∀ A : ℕ → Finset (Fin n), (∀ u > j, A u = ∅) → Prices j A price)
    (hn : 0 < n) (long : 12 ≤ j) (hj : j < 44) (gridmem : p ∈ grid n) :
    mass (book k hn hj) p ≤ Load.unitCap k * initialCost k p coarse price n j :=
  mass_bound k p coarse price hn long hj gridmem hp
    (priced_daily k p coarse price hp prices long hj)

theorem census_daily (long : 12 ≤ j) (hj : j < 44) :
    DailyCover k p coarse censusPrice n j :=
  priced_daily k p coarse censusPrice censusPrice_nn (census_prices hj) long hj

theorem census_mass (hn : 0 < n) (long : 12 ≤ j) (hj : j < 44) (gridmem : p ∈ grid n) :
    mass (book k hn hj) p ≤ Load.unitCap k * initialCost k p coarse censusPrice n j :=
  priced_mass k p coarse censusPrice censusPrice_nn (census_prices hj) hn long hj gridmem

#print axioms priced_mass
#print axioms census_daily
#print axioms census_mass
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
