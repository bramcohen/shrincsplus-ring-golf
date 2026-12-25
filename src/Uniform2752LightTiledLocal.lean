import Uniform2752LightLocalChecks
import Uniform2754LightStockTile
import Uniform2752LightPrefixChecks
import Uniform2754LightSourceTile

/-! UNTESTED. Source, cap and prefix reductions can be checked independently for each count pair. Only the width totals and the allocation sum span more than one pair. -/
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

theorem LocalChecks.of_tiles {t : Fin 28} {cuts : Thresholds} {base : Fin 3 → ℕ → Menu}
    {first : Window → ℕ} {last : Bool → Window → ℕ} {tags : Tags}
    {slots extra hits : Fin 3 → ℕ → ℕ} {T : Arrivals} {S : Stock}
    {a : ℕ → Fin 3 → ℕ} {cap : ℕ} (v : PrefixBounds)
    (flight : 19 ≤ t.val → Reuse.Check grid cuts t)
    (sources : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ flag d f g,
      (packedAt cuts 0 base t).sourceTile t first last flag d f g k x = true)
    (prices : ∀ i, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      (pricedLoad t cuts base first last).stockTile t tags slots extra hits T i (S i) k x = true)
    (bounds : ∀ i, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      prefixChecks (pricedLoad t cuts base first last) t tags slots extra T S v i k x = true)
    (paid : ∀ i, priceTotals (pricedLoad t cuts base first last) t hits v a i = true)
    (total : FittedLoad.markedAllocation a cap = true) :
    LocalChecks t cuts base first last tags slots extra hits T S a cap := by
  refine ⟨flight, ?_, ?_, fun i => (FittedLoad.stockTile_sound (prices i)).1,
    fun i => (FittedLoad.stockTile_sound (prices i)).2,
    markedRows_of_prefixChecks (pricedLoad t cuts base first last) t tags slots extra hits T S v a bounds paid, total⟩
  · intro k hk x hx
    obtain ⟨_, _, _, _, ok⟩ := sources k hk x hx
    exact (sourceTile_sound ok).1
  · intro h k hk x hx
    obtain ⟨_, _, _, _, ok⟩ := sources k hk x hx
    exact (sourceTile_sound ok).2 h

#print axioms LocalChecks.of_tiles
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
