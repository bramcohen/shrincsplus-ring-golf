import Uniform2752LightTileTerminal
import Uniform2752LightMixedPrefix
import Uniform2754LightStockLanes

/-! UNTESTED. A bound omitted from storage is computed in the budget and skipped in the per-tile check. -/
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

def TileData.prefixValues (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) (dense : PrefixMask) :=
  evalPrefix (D.load t base) t D.tags D.slots D.extra T S dense

def TileData.fill (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) (dense keep : PrefixMask) : TileData :=
  { D with bounds := mixedPrefix keep D.bounds (D.prefixValues t base T S dense) }

def TileData.laneCheck (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) (dense keep : PrefixMask) (i : Fin 3) (k x : ℕ) :=
  (D.load t base).laneStockTile t D.tags D.slots D.extra D.hits T i (S i) k x &&
    prefixTest keep D.bounds (D.prefixValues t base T S dense) i k x

theorem TileData.checked_fill {D : TileData} {t : Fin 28} {base : Fin 3 → ℕ → Menu}
    {T : Arrivals} {S : Stock} {dense keep : PrefixMask}
    (flight : 19 ≤ t.val → Reuse.Check grid D.cuts t)
    (sources : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ flag d f g,
      (packedAt D.cuts 0 base t).sourceTile t D.first D.last flag d f g k x = true)
    (tiles : ∀ i, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      D.laneCheck t base T S dense keep i k x = true) :
    (D.fill t base T S dense keep).Checked t base T S := by
  simp only [laneCheck, Bool.and_eq_true] at tiles
  refine ⟨flight, sources, ?_, ?_⟩
  · intro i k hk x hx
    rw [FittedLoad.stockTile_eq]
    exact (tiles i k hk x hx).1
  · intro i k hk x hx
    exact ⟨fun b => dense b i k x,
      (prefixTest_iff (D.load t base) t D.tags D.slots D.extra T S dense keep D.bounds i k x).mp
        (tiles i k hk x hx).2⟩

#print axioms TileData.checked_fill
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
