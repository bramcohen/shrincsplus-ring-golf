import Uniform2752LightSparseTerminal
import Uniform2752LightSharedNone
import Uniform2752LightLoadReceipts
/-! UNTESTED (never built; no toolchain). Self-contained allowance-parametric copy of the 2,753 module `Uniform2754LightSparseNone` (not imported): the allowance
`117578906000` is the argument `A`; proofs and allowance-free defs are copied from it. Original note: UNTESTED. `terminal_of_sparse` with the empty rate cache: no `PositiveData`, no `early` and `late` rate premises. The
rates are all computed (`noKeep`), and `noData` is a placeholder that is never read (`rateData_noKeep`). The remaining
premises are the base checks, the sources, the strip checks and the receipts. -/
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
  (Payload Strips rootFields threeFields fromStrips receipt receiptCheckAt)
open FittedLoad (Arrivals KeepRate PositiveData rateTest sharedArrivals StoredChecks)

/-- Rate data that is never read (`noKeep` ignores it); any value would do. -/
def noData : PositiveData := fun r i b =>
  _root_.Uniform2754.LightPositiveBatch.computedTables (den (Event.width i) b) (num (Event.width i) b) r

theorem terminal_of_sparse_noKeep_at (A : ℕ) {ι : Type}
    (base : ι → Fin 3 → ℕ → Menu) (pick : Fin 28 → ι)
    (C : ι → SparseStock) (cache : ∀ j, ∀ a, (C j).test (base j) a = true)
    {p tags : Fin 3 → ℕ → Menu} {hits : Fin 3 → ℕ → ℕ}
    (three : StoredChecks p tags hits) (data : Fin 28 → TileData)
    {P : RootPack} (ok : P.Valid)
    (s : Fin 28 → Strips)
    (rows : LateRows data)
    (sources : ∀ t : Fin 28, 3 ≤ t.val → ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      (packedAt (data t).cuts 0 (base (pick t)) t).sourceSplit t
        (data t).first (data t).last k x = true)
    (paid : ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ i, ∀ k ≤ t.val+1,
      (selectedStrip rows t lo (base (pick t))
        (sharedArrivals lastIndex t (sharedRates FittedLoad.noKeep noData))
        ((C (pick t)).stock (base (pick t))) i k).traceCheck (t.val+1) i k (s t) = true)
    (c : ℕ → ℕ)
    (first : receipt P 3 (threeFields (rawFields p) hits (traceAmount p tags threeRows)) = c 3)
    (later : ∀ t : Fin 28, 3 ≤ t.val → receipt P (t.val+1)
      (fromStrips (t.val+1) (rootFields (rawFields (base (pick t))) (data t).hits) (s t)) = c (t.val+1))
    (room : receiptCheckAt (A := A) c = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A :=
  terminal_of_sparse_at (A := A) FittedLoad.noKeep noData
    (FittedLoad.rates_noKeep noData).1 (FittedLoad.rates_noKeep noData).2
    base pick C cache three data ok s rows sources paid c first later room

#print axioms terminal_of_sparse_noKeep_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

