import Uniform2752LightLiveLastBridge
import Uniform2752LightSplitBridge
import Uniform2752LightLaneData

/-! UNTESTED. All seven price stages use the numeric evaluators. Prefix data omitted by the mask is computed from the active split list. -/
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


open FittedLoad (Arrivals)

def TileData.liveCheck (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) (keep : PrefixMask) (i : Fin 3) (k x : ℕ) :=
  let F := D.load t base
  F.liveFullTile t D.tags D.slots D.extra D.hits T i (S i) k x &&
    prefixTest keep D.bounds (splitBounds F t D.tags D.slots D.extra T S) i k x

def TileData.liveFill (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) (keep : PrefixMask) : TileData :=
  { D with bounds := mixedPrefix keep D.bounds
      (splitBounds (D.load t base) t D.tags D.slots D.extra T S) }

theorem TileData.live_checked {D : TileData} {t : Fin 28} {base : Fin 3 → ℕ → Menu}
    {T : Arrivals} {S : Stock} {keep : PrefixMask}
    (flight : 19 ≤ t.val → Reuse.Check grid D.cuts t)
    (sources : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ flag d f g,
      (packedAt D.cuts 0 base t).sourceTile t D.first D.last flag d f g k x = true)
    (tiles : ∀ i, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      D.liveCheck t base T S keep i k x = true) :
    (D.liveFill t base T S keep).Checked t base T S := by
  let dense : PrefixMask := fun _ _ _ _ => true
  have eq : D.liveFill t base T S keep = D.fill t base T S dense keep := by
    simp only [liveFill, fill, prefixValues, splitBounds_eq]
  rw [eq]
  apply TileData.checked_fill flight sources
  intro i k hk x hx
  rw [laneCheck, ← FittedLoad.stockTile_eq, FittedLoad.stockTile_full_eq,
    FittedLoad.laneFullTile_live, prefixValues, splitBounds_eq]
  exact tiles i k hk x hx

#print axioms TileData.live_checked
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
