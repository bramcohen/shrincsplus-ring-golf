import Uniform2752LightPackedPriceTerminal
import Uniform2752LightEndPayload
import Uniform2752LightLoadReceipts

/-! UNTESTED (never built; no toolchain). Self-contained, allowance-parametric port of the 2,753 module `Uniform2754LightEndTerminal`: the allowance is the argument `A`; the allowance-free defs are copied here from the original instead of imported. Original note: UNTESTED. Use the optional literal end rows in both the strip digit certificates and the row bounds. -/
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


open _root_.Uniform2754.LightNumericBill (Payload EndRows traceSum fitsRow receiptCheckAt)
open _root_.Uniform2754.LightLiveFit (unpackFast)
open _root_.Uniform2754.LightRootRead (pairedPacked)
open _root_.Uniform2754.LightRowPlan (total)

theorem terminal_of_end_rows_at (A : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu)
    (cuts : Fin 28 → Thresholds) (P : PackedPrices)
    (rows : LateRows (cachedTiles base cuts P.tagRows))
    (E : Fin 28 → Fin 3 → EndRows)
    (p : Fin 3 → ℕ → Menu) (start : Payload) (init : start = initialPayload p)
    (tags : PriceBlocks base cuts P)
    (ends : EndsValid base cuts P E)
    (digits : ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ i, ∀ k ≤ t.val+1, ∀ b, 1 ≤ b → b ≤ 7 →
      0 < (P.sums t b i).1 →
      unpackFast (P.sums t b i).1 (P.sums t b i).2 k =
        traceSum (t.val+1) i k ((endFamily base cuts P rows E t lo i k).inputs k) b)
    (limits : Fin 28 → _root_.Uniform2754.LightRowPlan.Rows) (caps : ℕ → ℕ)
    (first : ∀ b < 7, ∀ i, fitsRow pairedPacked 3 start b i (limits 2 b i) = true)
    (later : ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ b < 8, ∀ i, fitsRow pairedPacked (t.val+1)
      (endPayload base cuts P rows E t lo) b i (limits t b i) = true)
    (loads : ∀ t : Fin 28, 2 ≤ t.val →
      _root_.Uniform2754.LightRowPlan.total (t.val+1) (limits t) ≤ caps (t.val+1) * 10^6)
    (room : receiptCheckAt (A := A) caps = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A := by
  subst start
  refine terminal_of_packed_prices_at (A := A) base cuts P rows p tags ?_ limits caps first ?_ loads room
  · intro t lo i k hk b hb hi active
    have h := digits t lo i k hk b hb hi active
    rw [endFamily_eq base cuts P rows E ends t lo] at h
    exact h
  · intro t lo b hb i
    have h := later t lo b hb i
    rw [endPayload_eq base cuts P rows E ends t lo] at h
    exact h

#print axioms terminal_of_end_rows_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

