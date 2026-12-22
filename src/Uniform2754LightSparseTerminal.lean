import Uniform2754LightTraceTerminal
import Uniform2754LightSourceSplit
import Uniform2754LightSparseStock

/-! UNTESTED. Derive base fields directly from the menu. Each retained key carries twelve values and need only be checked once across all loads. -/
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
  (Payload Strips rootFields threeFields fromStrips receipt receiptCheck)
open FittedLoad (Arrivals KeepRate PositiveData rateTest sharedArrivals StoredChecks)

def rawFields (p : Fin 3 → ℕ → Menu) : Payload :=
  fun i n => p i 6 (n/2) (n%2)

theorem rawFields_ok (p : Fin 3 → ℕ → Menu) : BaseFields (rawFields p) p := by
  intro i g _ j hj
  rw [rawFields, show (2*g+j)/2 = g by omega, show (2*g+j)%2 = j by omega]

def SparseStock.stock (C : SparseStock) (p : Fin 3 → ℕ → Menu) :=
  mixedStock p C.keep (sixStock p C.words)

theorem terminal_of_sparse {ι : Type} (rates : KeepRate) (X : PositiveData)
    (early : ∀ i b, 2 ≤ b → b ≤ 4 → ∀ r ≤ 28, rateTest rates X i b r = true)
    (late : ∀ r ≤ 28, rateTest rates X 0 5 r = true)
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
        (sharedArrivals lastIndex t (sharedRates rates X))
        ((C (pick t)).stock (base (pick t))) i k).traceCheck (t.val+1) i k (s t) = true)
    (c : ℕ → ℕ)
    (first : receipt P 3 (threeFields (rawFields p) hits (traceAmount p tags threeRows)) = c 3)
    (later : ∀ t : Fin 28, 3 ≤ t.val → receipt P (t.val+1)
      (fromStrips (t.val+1) (rootFields (rawFields (base (pick t))) (data t).hits) (s t)) = c (t.val+1))
    (room : receiptCheck c = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ 117578906000 := by
  refine terminal_of_traces rates X early late base (fun j => (C j).keep)
    (fun j => sixStock (base j) (C j).words) (fun _ => 28) pick
    (fun j => (C j).valid (base j) (cache j) 28) (fun t _ => by omega) three data ok
    (fun j => rawFields (base j)) (fun j => rawFields_ok (base j))
    (rawFields p) (rawFields_ok p) s rows ?_ paid c first later room
  intro t lo
  exact sources_of_split _ _ _ _ (sources t lo)

#print axioms terminal_of_sparse
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
