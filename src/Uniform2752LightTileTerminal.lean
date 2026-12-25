import Uniform2752LightTileData
import Uniform2752LightCacheTerminal
import Uniform2752LightTerminalAt

/-! UNTESTED (never built; no toolchain). Allowance-parametric form of the 2,753 module `Uniform2754LightTileTerminal`: the allowance
`117578906000` is the argument `A`; proofs are the amine ones; allowance-free defs come from the imported `Uniform2754LightTileTerminal`. Original note: UNTESTED. Every row allowance and load ceiling is derived. The remaining budget test compares one computed total. -/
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


open FittedLoad (Arrivals KeepRate PositiveData rateTest sharedArrivals StoredChecks)

structure TileData.Checked (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) : Prop where
  flight : 19 ≤ t.val → Reuse.Check grid D.cuts t
  sources : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ flag d f g,
    (packedAt D.cuts 0 base t).sourceTile t D.first D.last flag d f g k x = true
  prices : ∀ i, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
    (D.load t base).stockTile t D.tags D.slots D.extra D.hits T i (S i) k x = true
  bounds : ∀ i, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ dense,
    routedPrefixes (D.load t base) t D.tags D.slots D.extra T S D.bounds i k x dense = true

theorem tile_local (D : TileData) (t : Fin 28) (lo : 3 ≤ t.val) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) (r : D.Checked t base T S) :
    LocalChecks t D.cuts base D.first D.last D.tags D.slots D.extra D.hits T S
      (tileUnits (D.load t base) t D.hits D.bounds)
      (tileCap (D.load t base) t D.hits D.bounds) :=
  LocalChecks.of_routes D.bounds lo r.flight r.sources r.prices r.bounds

#print axioms tile_local

theorem tileBudget_three (p tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (base : Fin 28 → Fin 3 → ℕ → Menu) (data : Fin 28 → TileData) :
    tileBudget p tags hits base data 3 = FittedLoad.storedCap p tags hits := by
  unfold tileBudget
  rw [if_pos rfl]

#print axioms tileBudget_three

theorem tile_three {p tags : Fin 3 → ℕ → Menu} {hits : Fin 3 → ℕ → ℕ}
    (base : Fin 28 → Fin 3 → ℕ → Menu) (data : Fin 28 → TileData)
    (three : StoredChecks p tags hits) :
    ∃ p' tags' hits' a, FittedLoad.ThreeSupplied p' tags' hits' a (tileBudget p tags hits base data 3) := by
  rw [tileBudget_three]
  exact ⟨p, tags, hits, _, three.supplied⟩

#print axioms tile_three

theorem tile_rows {ι : Type} (rates : KeepRate) (X : PositiveData)
    (base : ι → Fin 3 → ℕ → Menu) (keep : ι → KeepTriple) (saved : ι → Stock)
    (pick : Fin 28 → ι) (p tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (data : Fin 28 → TileData)
    (rows : ∀ t : Fin 28, 3 ≤ t.val → (data t).Checked t (base (pick t))
      (sharedArrivals lastIndex t (sharedRates rates X))
      (mixedStock (base (pick t)) (keep (pick t)) (saved (pick t)))) :
    ∀ t : Fin 28, 3 ≤ t.val → ∃ cuts first last tg slots extra ht a,
      LocalChecks t cuts (base (pick t)) first last tg slots extra ht
        (sharedArrivals lastIndex t (sharedRates rates X))
        (mixedStock (base (pick t)) (keep (pick t)) (saved (pick t))) a
        (tileBudget p tags hits (fun t => base (pick t)) data (t.val+1)) := by
  intro t lo
  have r := rows t lo
  rw [tileBudget_later _ _ _ _ _ t lo]
  exact ⟨(data t).cuts, (data t).first, (data t).last, (data t).tags, (data t).slots,
    (data t).extra, (data t).hits, _, tile_local (data t) t lo _ _ _ r⟩

#print axioms tile_rows

theorem terminal_of_tiles_at (A : ℕ) {ι : Type} (rates : KeepRate) (X : PositiveData)
    (early : ∀ i b, 2 ≤ b → b ≤ 4 → ∀ r ≤ 28, rateTest rates X i b r = true)
    (late : ∀ r ≤ 28, rateTest rates X 0 5 r = true)
    (base : ι → Fin 3 → ℕ → Menu) (keep : ι → KeepTriple) (saved : ι → Stock)
    (limit : ι → ℕ) (pick : Fin 28 → ι)
    (cache : ∀ j, CacheValid (base j) (keep j) (saved j) (limit j))
    (size : ∀ t : Fin 28, 3 ≤ t.val → t.val+1 ≤ limit (pick t))
    {p tags : Fin 3 → ℕ → Menu} {hits : Fin 3 → ℕ → ℕ}
    (three : StoredChecks p tags hits) (data : Fin 28 → TileData)
    (rows : ∀ t : Fin 28, 3 ≤ t.val → (data t).Checked t (base (pick t))
      (sharedArrivals lastIndex t (sharedRates rates X))
      (mixedStock (base (pick t)) (keep (pick t)) (saved (pick t))))
    (room : loadPlanCheckAt (A := A) (tileBudget p tags hits (fun t => base (pick t)) data) = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A :=
  terminal_of_caches_at (A := A) (tileBudget p tags hits (fun t => base (pick t)) data)
    rates X early late base keep saved limit pick cache size
    (tile_three (fun t => base (pick t)) data three)
    (tile_rows rates X base keep saved pick p tags hits data rows) room

#print axioms terminal_of_tiles_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

