import Uniform2754LightPayloadBridge
import Uniform2754LightTileTerminal

/-! UNTESTED. The terminal certificate can use the Init-only budget on flat tables. Only active entries must match the tile data. -/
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


open _root_.Uniform2754.LightNumericBill (Payload packBill readBill budget)
open FittedLoad (Arrivals KeepRate PositiveData rateTest sharedArrivals StoredChecks)

theorem terminal_of_payload {ι : Type} (rates : KeepRate) (X : PositiveData)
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

    {P : RootPack} (ok : P.Valid) {w : Fin 3 → ℕ × ℕ} (hw : ∀ i, w i = widthWeight i)
    (v : ℕ → Payload)
    (first : payloadSlice 3 (v 3) = payloadSlice 3 (packBill
      (pooledInputs 2 (FittedLoad.three p) hits
        (fun b i => (FittedLoad.storedRatio p tags hits b i).1))))
    (later : ∀ t : Fin 28, 3 ≤ t.val →
      payloadSlice (t.val+1) (v (t.val+1)) = payloadSlice (t.val+1) (packBill
        (pooledInputs t ((data t).load t (base (pick t))) (data t).hits
          (fun b i => tileTotal (t.val+1) ((data t).bounds b i)))))
    (room : _root_.Uniform2754.LightNumericBill.budget P (fun q => readBill w q (v q)) = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ 117578906000 := by
  apply terminal_of_tiles rates X early late base keep saved limit pick cache size three data rows
  have eq := finite_budget ok p tags hits (fun t => base (pick t)) data
    (fun q => readBill w q (v q))
    (payload_agree hw 2 (FittedLoad.three p) hits
      (fun b i => (FittedLoad.storedRatio p tags hits b i).1) (v 3) first)
    (fun t lo => payload_agree hw t ((data t).load t (base (pick t))) (data t).hits
      (fun b i => tileTotal (t.val+1) ((data t).bounds b i)) _ (later t lo))
  exact eq.symm.trans room

#print axioms terminal_of_payload
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
