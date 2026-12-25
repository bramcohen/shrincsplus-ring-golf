import Uniform2752LightTiledLocal
import Uniform2752LightPrefixRoute
import Uniform2752LightTileUnits
import Uniform2754LightRowPlanBridge

/-! UNTESTED. Independent choices of price depth and prefix route suffice. Both the row allocations and their common ceiling are determined by the tile bounds. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad

open FittedLoad (Arrivals Tags)

def tileCap (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ) (v : PrefixBounds) :=
  _root_.Uniform2754.LightRowPlan.cap (t.val+1) (tileUnits F t hits v)

theorem LocalChecks.of_routes {t : Fin 28} {cuts : Thresholds} {base : Fin 3 → ℕ → Menu}
    {first : Window → ℕ} {last : Bool → Window → ℕ} {tags : Tags}
    {slots extra hits : Fin 3 → ℕ → ℕ} {T : Arrivals} {S : Stock}
    (v : PrefixBounds) (later : 3 ≤ t.val)
    (flight : 19 ≤ t.val → Reuse.Check grid cuts t)
    (sources : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ flag d f g,
      (packedAt cuts 0 base t).sourceTile t first last flag d f g k x = true)
    (prices : ∀ i, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      (pricedLoad t cuts base first last).stockTile t tags slots extra hits T i (S i) k x = true)
    (bounds : ∀ i, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ dense,
      routedPrefixes (pricedLoad t cuts base first last) t tags slots extra T S v i k x dense = true) :
    LocalChecks t cuts base first last tags slots extra hits T S
      (tileUnits (pricedLoad t cuts base first last) t hits v)
      (tileCap (pricedLoad t cuts base first last) t hits v) := by
  refine LocalChecks.of_tiles v flight sources prices ?_
    (priceTotals_auto (pricedLoad t cuts base first last) t hits v) ?_
  · intro i k hk x hx
    obtain ⟨dense, ok⟩ := bounds i k hk x hx
    rwa [routedPrefixes_eq] at ok
  · exact (allocation_later_min (t.val+1) (by omega) _ _).mpr le_rfl

#print axioms LocalChecks.of_routes
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
