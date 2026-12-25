import Uniform2752LightSparseExact
import Uniform2752LightExactTile
import Uniform2754LightStripCache
import Uniform2752LightFoldedFields
import Uniform2754LightPairedPacked
import Uniform2752LightLoadReceipts

/-! UNTESTED (never built; no toolchain). Self-contained, allowance-parametric port of the 2,753 module `Uniform2754LightDirectTerminal`: the allowance is the argument `A`; the allowance-free defs are copied here from the original instead of imported. Original note: UNTESTED. Reconstruct source functions, stock, rates and load-three fields. Only cached strip totals need certificates. -/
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


open _root_.Uniform2754.LightNumericBill
  (Payload Strips StripCache StripFamily fillStrips testSaved traceCheck_fill
   rootFields threeFields fromStrips receipt receiptCheckAt)
open _root_.Uniform2754.LightRootRead (pairedPacked pairedPacked_valid)

def initialPayload (p : Fin 3 → ℕ → Menu) : Payload :=
  let f := FittedLoad.neutralMenu p
  threeFields (rawFields f) (FittedLoad.foldedHits f)
    (traceAmount f (FittedLoad.foldedTags f) threeRows)

variable (base : Fin 28 → Fin 3 → ℕ → Menu) (data : Fin 28 → TileData)

def exactTiles (t : Fin 28) := (data t).withExactSources t (base t)

theorem exactTiles_cuts (t : Fin 28) : (exactTiles base data t).cuts = (data t).cuts :=
  (data t).withExactSources_cuts t (base t)

theorem exactTiles_hits (t : Fin 28) : (exactTiles base data t).hits = (data t).hits :=
  (data t).withExactSources_hits t (base t)

theorem exactTiles_first (t : Fin 28) :
    (exactTiles base data t).first =
      ((packedAt (exactTiles base data t).cuts 0 (base t) t).load t).first :=
  (data t).withExactSources_first t (base t)

theorem exactTiles_last (t : Fin 28) :
    (exactTiles base data t).last =
      ((packedAt (exactTiles base data t).cuts 0 (base t) t).load t).last :=
  (data t).withExactSources_last t (base t)


variable (rows : LateRows data)

/-- The late rows of `data`, read at the exact-source tiles (same cuts). -/
def exactRows : LateRows (exactTiles base data) := fun t h i => by
  rw [exactTiles_cuts base data t]
  exact rows t h i

def directFamily (t : Fin 28) (lo : 3 ≤ t.val) : StripFamily :=
  selectedStrip (data := exactTiles base data) (exactRows base data rows) t lo (base t)
    (FittedLoad.sharedArrivals lastIndex t (sharedRates FittedLoad.noKeep noData))
    (emptyStock.stock (base t))


variable (cache : Fin 28 → StripCache)

def directTotals (t : Fin 28) : Strips :=
  if lo : 3 ≤ t.val then fillStrips (t.val+1) (directFamily base data rows t lo) (cache t)
  else fun _ _ _ => 0


theorem terminal_of_direct_at (A : ℕ) (p : Fin 3 → ℕ → Menu)
    (price : ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ i, ∀ k ≤ t.val+1,
      (directFamily base data rows t lo i k).priceCheck (t.val+1) i k = true)
    (saved : ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ i, ∀ k ≤ t.val+1,
      testSaved (t.val+1) i k (directFamily base data rows t lo i k) (cache t) = true)
    (c : ℕ → ℕ)
    (first : receipt pairedPacked 3 (initialPayload p) = c 3)
    (later : ∀ t : Fin 28, 3 ≤ t.val → receipt pairedPacked (t.val+1)
      (fromStrips (t.val+1) (rootFields (rawFields (base t)) (data t).hits)
        (directTotals base data rows cache t)) = c (t.val+1))
    (room : receiptCheckAt (A := A) c = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A := by
  refine terminal_of_sparse_exact_at (A := A) base id (fun _ => emptyStock)
    (fun t => emptyStock_test (base t)) (FittedLoad.folded_fields p) (exactTiles base data)
    pairedPacked_valid (directTotals base data rows cache) (exactRows base data rows)
    (fun t _ => exactTiles_first base data t) (fun t _ => exactTiles_last base data t) ?_ c first
    (fun t lo => by rw [exactTiles_hits base data t]; exact later t lo) room
  intro t lo i k hk
  rw [directTotals, dif_pos lo]
  exact traceCheck_fill (t.val+1) i k (directFamily base data rows t lo) (cache t)
    (price t lo i k hk) (saved t lo i k hk)

#print axioms terminal_of_direct_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

