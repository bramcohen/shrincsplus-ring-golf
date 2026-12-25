import Uniform2752LightBaseFields
import Uniform2752LightReceiptPlan

/-! UNTESTED. The menu check is indexed by cache entry. Later bills can use live prefix bounds directly with no separately stored cell table. -/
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

theorem plan_of_strips_at (A : ℕ) {ι : Type} {P : RootPack} (ok : P.Valid)
    (p tags : Fin 3 → ℕ → Menu) (hits : Payload)
    (base : ι → Fin 3 → ℕ → Menu) (pick : Fin 28 → ι) (data : Fin 28 → TileData)
    (raw : ι → Payload) (checked : ∀ j, BaseFields (raw j) (base j))
    (start : Payload) (initial : BaseFields start p)
    (amount : ℕ → Fin 3 → ℕ)
    (six : ∀ b, 1 ≤ b → b ≤ 6 → ∀ i,
      amount b i = (FittedLoad.storedRatioFolded p tags hits b i).1)
    (s : Fin 28 → Strips)
    (paid : ∀ t : Fin 28, 3 ≤ t.val → ∀ b, 1 ≤ b → b ≤ 7 → ∀ i, ∀ k ≤ t.val+1,
      stripTest (t.val+1) (data t).bounds (s t) b i k = true)
    (c : ℕ → ℕ)
    (first : receipt P 3 (threeFields start hits amount) = c 3)
    (later : ∀ t : Fin 28, 3 ≤ t.val → receipt P (t.val+1)
      (fromStrips (t.val+1) (rootFields (raw (pick t)) (data t).hits) (s t)) = c (t.val+1)) :
    loadPlanCheckAt (A := A) (tileBudget p tags hits (fun t => base (pick t)) data) = receiptCheckAt A c := by
  let v : ℕ → Payload := fun q =>
    if h : 4 ≤ q ∧ q ≤ 28 then
      let t : Fin 28 := ⟨q-1, by omega⟩
      fromStrips q (rootFields (raw (pick t)) (data t).hits) (s t)
    else threeFields start hits amount
  have low : v 3 = threeFields start hits amount := by simp [v]
  have high (t : Fin 28) (lo : 3 ≤ t.val) :
      v (t.val+1) = fromStrips (t.val+1) (rootFields (raw (pick t)) (data t).hits) (s t) := by
    simp only [v, dif_pos (show 4 ≤ t.val+1 ∧ t.val+1 ≤ 28 by omega)] <;> rfl
  refine plan_of_receipts_at A ok p tags hits (fun t => base (pick t)) data v ?_ ?_ c ?_
  · rw [low]
    exact three_payload initial tags hits amount six
  · intro t lo
    rw [high t lo]
    exact (data t).payload (checked (pick t)) t (s t) (paid t lo)
  · intro q lo hi
    by_cases h : q = 3
    · subst q
      rw [low]
      exact first
    let t : Fin 28 := ⟨q-1, by omega⟩
    have ht : 3 ≤ t.val := by change 3 ≤ q-1; omega
    have eq : q = t.val+1 := by change q = q-1+1; omega
    rw [eq, high t ht]
    exact later t ht

#print axioms plan_of_strips_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
