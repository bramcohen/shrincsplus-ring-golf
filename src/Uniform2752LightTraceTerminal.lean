import Uniform2752LightSelectedStrip
import Uniform2752LightThreeTraceRows
import Uniform2752LightStripTerminal
import Uniform2752LightLateOfFlight
import Uniform2752LightLoadReceipts

/-! UNTESTED (never built; no toolchain). Allowance-parametric form of the 2,753 module `Uniform2754LightTraceTerminal`: the allowance
`117578906000` is the argument `A`; proofs are the amine ones; allowance-free defs come from the imported `Uniform2754LightTraceTerminal`. Original note: UNTESTED. Use the public stream families for loads three through nineteen. The supplied late rows also discharge the flight checks. -/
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

theorem terminal_of_traces_at (A : ℕ) {ι : Type} (rates : KeepRate) (X : PositiveData)
    (early : ∀ i b, 2 ≤ b → b ≤ 4 → ∀ r ≤ 28, rateTest rates X i b r = true)
    (late : ∀ r ≤ 28, rateTest rates X 0 5 r = true)
    (base : ι → Fin 3 → ℕ → Menu) (keep : ι → KeepTriple) (saved : ι → Stock)
    (limit : ι → ℕ) (pick : Fin 28 → ι)
    (cache : ∀ j, CacheValid (base j) (keep j) (saved j) (limit j))
    (size : ∀ t : Fin 28, 3 ≤ t.val → t.val+1 ≤ limit (pick t))
    {p tags : Fin 3 → ℕ → Menu} {hits : Fin 3 → ℕ → ℕ}
    (three : StoredChecks p tags hits) (data : Fin 28 → TileData)
    {P : RootPack} (ok : P.Valid)
    (raw : ι → Payload) (checked : ∀ j, BaseFields (raw j) (base j))
    (start : Payload) (initial : BaseFields start p)
    (s : Fin 28 → Strips)
    (rows : LateRows data)
    (sources : ∀ t : Fin 28, 3 ≤ t.val → ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ flag d f g,
      (packedAt (data t).cuts 0 (base (pick t)) t).sourceTile t
        (data t).first (data t).last flag d f g k x = true)
    (paid : ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ i, ∀ k ≤ t.val+1,
      (selectedStrip rows t lo (base (pick t))
        (sharedArrivals lastIndex t (sharedRates rates X))
        (mixedStock (base (pick t)) (keep (pick t)) (saved (pick t))) i k).traceCheck (t.val+1) i k (s t) = true)
    (c : ℕ → ℕ)
    (first : receipt P 3 (threeFields start hits (traceAmount p tags threeRows)) = c 3)
    (later : ∀ t : Fin 28, 3 ≤ t.val → receipt P (t.val+1)
      (fromStrips (t.val+1) (rootFields (raw (pick t)) (data t).hits) (s t)) = c (t.val+1))
    (room : receiptCheckAt (A := A) c = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A := by
  refine terminal_of_strips_at (A := A) rates X early late base keep saved limit pick cache size three
    data ok raw checked start initial (traceAmount p tags threeRows) (six_three p tags hits)
    s (fun t lo => flight_of_trace (rows t lo)) sources ?_ c first later room
  intro t lo i k hk
  rw [← selectedStrip_eq rows t lo]
  exact paid t lo i k hk

#print axioms terminal_of_traces_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

