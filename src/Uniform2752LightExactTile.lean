import Uniform2752LightSparseExact
import Uniform2752LightTileData

/-! UNTESTED. `TileData.withExactSources D t base` sets the first and last source functions to those of
`(packedAt D.cuts 0 base t).load t` and the (unused) prefix bounds to zero; cuts, tags, slots, extras and hits are kept.
`withExactSources_sourceSplit` is the sources check for every `(k, x)` (from `sourceSplit_exact`), and the first and last
equalities are `rfl`. `emptyStock` is a sparse stock with no literal entries, whose test is vacuous. No `sorry`. -/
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

/-- The tile data with the actual source functions of the stored load; the prefix bounds are unused and set to zero. -/
def TileData.withExactSources (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu) : TileData :=
  { D with
    first := ((packedAt D.cuts 0 base t).load t).first
    last := ((packedAt D.cuts 0 base t).load t).last
    bounds := fun _ _ _ _ => 0 }

theorem TileData.withExactSources_cuts (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu) :
    (D.withExactSources t base).cuts = D.cuts := rfl

theorem TileData.withExactSources_hits (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu) :
    (D.withExactSources t base).hits = D.hits := rfl

theorem TileData.withExactSources_first (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu) :
    (D.withExactSources t base).first = ((packedAt (D.withExactSources t base).cuts 0 base t).load t).first := rfl

theorem TileData.withExactSources_last (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu) :
    (D.withExactSources t base).last = ((packedAt (D.withExactSources t base).cuts 0 base t).load t).last := rfl

theorem TileData.withExactSources_sourceSplit (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu) (k x : ℕ) :
    (packedAt (D.withExactSources t base).cuts 0 base t).sourceSplit t
      (D.withExactSources t base).first (D.withExactSources t base).last k x = true :=
  sourceSplit_exact (packedAt D.cuts 0 base t) t k x

/-- A stock with no literal entries: every key is missing, and the test is vacuous. -/
def emptyStock : SparseStock where
  size := 0
  key := fun i => i.elim0
  values := fun i => i.elim0
  index := fun _ => 0

theorem emptyStock_test (base : Fin 3 → ℕ → Menu) : ∀ a, emptyStock.test base a = true :=
  fun a => a.elim0

#print axioms TileData.withExactSources_sourceSplit
#print axioms emptyStock_test
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
