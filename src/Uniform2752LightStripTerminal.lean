import Uniform2752LightDirectStrips
import Uniform2752LightStripPlan
import Uniform2752LightLoadReceipts
import Uniform2752LightTileTerminal

/-! UNTESTED (never built; no toolchain). Allowance-parametric form of the 2,753 module `Uniform2754LightStripTerminal`: the allowance
`117578906000` is the argument `A`; proofs are the amine ones; allowance-free defs come from the imported `Uniform2754LightStripTerminal`. Original note: UNTESTED. A direct strip supplies both the live price checks and the bounded totals. The final test adds only 26 load receipts. -/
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

theorem terminal_of_strips_at (A : ℕ) {ι : Type} (rates : KeepRate) (X : PositiveData)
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
    (amount : ℕ → Fin 3 → ℕ)
    (six : ∀ b, 1 ≤ b → b ≤ 6 → ∀ i,
      amount b i = (FittedLoad.storedRatioFolded p tags hits b i).1)
    (s : Fin 28 → Strips)
    (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid (data t).cuts t)
    (sources : ∀ t : Fin 28, 3 ≤ t.val → ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ flag d f g,
      (packedAt (data t).cuts 0 (base (pick t)) t).sourceTile t
        (data t).first (data t).last flag d f g k x = true)
    (paid : ∀ t : Fin 28, 3 ≤ t.val → ∀ i, ∀ k ≤ t.val+1,
      (data t).liveStrip t (base (pick t))
        (sharedArrivals lastIndex t (sharedRates rates X))
        (mixedStock (base (pick t)) (keep (pick t)) (saved (pick t))) (s t) i k = true)
    (c : ℕ → ℕ)
    (first : receipt P 3 (threeFields start hits amount) = c 3)
    (later : ∀ t : Fin 28, 3 ≤ t.val → receipt P (t.val+1)
      (fromStrips (t.val+1) (rootFields (raw (pick t)) (data t).hits) (s t)) = c (t.val+1))
    (room : receiptCheckAt (A := A) c = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A := by
  let filled := fun t => (data t).direct t (base (pick t))
    (sharedArrivals lastIndex t (sharedRates rates X))
    (mixedStock (base (pick t)) (keep (pick t)) (saved (pick t)))
  have h (t : Fin 28) (lo : 3 ≤ t.val) :=
    TileData.direct_checked (D := data t) (t := t) (base := base (pick t))
      (flight t) (sources t lo) (paid t lo)
  refine terminal_of_tiles_at (A := A) rates X early late base keep saved limit pick cache size three
    filled (fun t lo => (h t lo).1) ?_
  exact (plan_of_strips_at A ok p tags hits base pick filled raw checked start initial amount six
    s (fun t lo => (h t lo).2) c first later).trans room

#print axioms terminal_of_strips_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

