import Uniform2752LightFittedTiles
import Uniform2752LightDirectTerminal
import Uniform2752LightLoadReceipts

/-! UNTESTED (never built; no toolchain). Self-contained, allowance-parametric port of the 2,753 module `Uniform2754LightComputedReceipt`: the allowance is the argument `A`; the allowance-free defs are copied here from the original instead of imported. Original note: UNTESTED. A single receipt inequality suffices once the nine late streams are present. No supplied strip totals or price tables. -/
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


open _root_.Uniform2754.LightNumericBill (receipt receiptCheckAt rootFields fromStrips no_saved)
open _root_.Uniform2754.LightRootRead (pairedPacked)

variable (base : Fin 28 → Fin 3 → ℕ → Menu) (cuts : Fin 28 → Thresholds)
  (rows : LateRows (fittedTiles base cuts)) (p : Fin 3 → ℕ → Menu)

def laterReceipt (t : Fin 28) :=
  receipt pairedPacked (t.val+1)
    (fromStrips (t.val+1)
      (rootFields (rawFields (base t)) (fittedTiles base cuts t).hits)
      (directTotals base (fittedTiles base cuts) rows (fun _ _ _ _ => none) t))

def computedReceipt (q : ℕ) :=
  if q = 3 then receipt pairedPacked 3 (initialPayload p)
  else if h : q-1 < 28 then laterReceipt base cuts rows ⟨q-1, h⟩ else 0

theorem computedReceipt_later (t : Fin 28) (lo : 3 ≤ t.val) :
    laterReceipt base cuts rows t = computedReceipt base cuts rows p (t.val+1) := by
  rw [computedReceipt, if_neg (by omega), dif_pos (by omega)] <;> rfl

theorem computedReceipt_three :
    computedReceipt base cuts rows p 3 = receipt pairedPacked 3 (initialPayload p) := by
  rw [computedReceipt, if_pos rfl]

theorem terminal_of_computed_at (A : ℕ)
    (room : receiptCheckAt (A := A) (computedReceipt base cuts rows p) = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A :=
  terminal_of_direct_at (A := A) base (fittedTiles base cuts) rows (fun _ _ _ _ => none) p
    (fun t lo i k _ => fittedTiles_price base cuts rows t lo i k)
    (fun _ _ _ _ _ => no_saved _ _ _ _)
    (computedReceipt base cuts rows p) (computedReceipt_three base cuts rows p).symm (computedReceipt_later base cuts rows p) room

#print axioms terminal_of_computed_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

