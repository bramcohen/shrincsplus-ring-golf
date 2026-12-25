import Uniform2752LightCachedTiles
import Uniform2752LightReceiptCeilings
import Uniform2752LightDirectTerminal
import Uniform2752LightLoadReceipts
import Uniform2752LightReceiptCeilings

/-! UNTESTED (never built; no toolchain). Self-contained, allowance-parametric port of the 2,753 module `Uniform2754LightCachedReceipts`: the allowance is the argument `A`; the allowance-free defs are copied here from the original instead of imported. Original note: UNTESTED. The tag and strip caches may be populated independently. The final check runs only on per-load ceilings. -/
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
  (StripCache testSaved receipt receiptCheckAt receiptCheckAt_of_limits rootFields fromStrips)
open _root_.Uniform2754.LightRootRead (pairedPacked)
open _root_.Uniform2754.LightLiveFit (TagCache)

variable (base : Fin 28 → Fin 3 → ℕ → Menu) (cuts : Fin 28 → Thresholds)
  (cache : Fin 28 → Fin 3 → TagCache) (rows : LateRows (cachedTiles base cuts cache))
  (s : Fin 28 → StripCache)

def cachedPayload (t : Fin 28) :=
  fromStrips (t.val+1)
    (rootFields (rawFields (base t)) (cachedTiles base cuts cache t).hits)
    (directTotals base (cachedTiles base cuts cache) rows s t)

theorem terminal_of_cached_receipts_at (A : ℕ) (p : Fin 3 → ℕ → Menu)
    (tags : SavedPrices base cuts cache)
    (saved : ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ i, ∀ k ≤ t.val+1,
      testSaved (t.val+1) i k
        (directFamily base (cachedTiles base cuts cache) rows t lo i k) (s t) = true)
    (caps : ℕ → ℕ)
    (first : receipt pairedPacked 3 (initialPayload p) ≤ caps 3)
    (later : ∀ t : Fin 28, 3 ≤ t.val →
      receipt pairedPacked (t.val+1) (cachedPayload base cuts cache rows s t) ≤ caps (t.val+1))
    (room : receiptCheckAt (A := A) caps = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A := by
  obtain ⟨cost, hcost⟩ : ∃ cost : ℕ → ℕ, cost = fun q : ℕ =>
      if q = 3 then receipt pairedPacked 3 (initialPayload p)
      else if h : q-1 < 28 then
        receipt pairedPacked q (cachedPayload base cuts cache rows s ⟨q-1,h⟩) else 0 := ⟨_, rfl⟩
  have c3 : cost 3 = receipt pairedPacked 3 (initialPayload p) := by
    rw [hcost]
    exact if_pos rfl
  have paid (t : Fin 28) (lo : 3 ≤ t.val) :
      cost (t.val+1) = receipt pairedPacked (t.val+1) (cachedPayload base cuts cache rows s t) := by
    rw [hcost]
    dsimp only
    rw [if_neg (by omega), dif_pos (show t.val+1-1 < 28 by omega)]
    have e : (⟨t.val+1-1, by omega⟩ : Fin 28) = t := Fin.ext (by simp)
    rw [e]
  refine terminal_of_direct_at (A := A) base (cachedTiles base cuts cache) rows s p
    (fun t lo i k _ => cachedTiles_price base cuts cache tags rows t lo i k)
    saved cost c3.symm (fun t lo => (paid t lo).symm)
    (receiptCheckAt_of_limits (A := A) cost caps (by rw [c3]; exact first) ?_ room)
  intro j hj
  have lo : 3 ≤ 3 + j := Nat.le_add_right _ _
  have h3j : 3 + j < 28 := by omega
  have := paid ⟨3+j, h3j⟩ lo
  show cost (3+j+1) ≤ caps (3+j+1)
  rw [this]
  exact later ⟨3+j, h3j⟩ lo

#print axioms terminal_of_cached_receipts_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

