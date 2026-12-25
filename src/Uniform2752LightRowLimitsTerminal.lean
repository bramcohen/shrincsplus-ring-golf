import Uniform2752LightComputedReceipt
import Uniform2752LightReceiptCeilings
import Uniform2754LightFitsRow
import Uniform2752LightLoadReceipts
/-! UNTESTED (never built; no toolchain). Self-contained allowance-parametric copy of the 2,753 module `Uniform2754LightRowLimitsTerminal` (not imported): the allowance
`117578906000` is the argument `A`; proofs and allowance-free defs are copied from it. Original note: UNTESTED. Each row proof checks one width at one stage. The final two comparisons use only small integer limits. -/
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
  (Payload fromStrips rootFields fitsRow receipt_le_of_fits receiptCheckAt receiptCheckAt_of_limits)
open _root_.Uniform2754.LightRootRead (pairedPacked)
open _root_.Uniform2754.LightRowPlan (Rows total)

variable (base : Fin 28 → Fin 3 → ℕ → Menu) (cuts : Fin 28 → Thresholds)
  (rows : LateRows (fittedTiles base cuts)) (p : Fin 3 → ℕ → Menu)

def receiptFields (t : Fin 28) : Payload :=
  if t.val = 2 then initialPayload p else
  fromStrips (t.val+1)
    (rootFields (rawFields (base t)) (fittedTiles base cuts t).hits)
    (directTotals base (fittedTiles base cuts) rows (fun _ _ _ _ => none) t)

theorem terminal_of_row_limits_at (A : ℕ) (limits : Fin 28 → _root_.Uniform2754.LightRowPlan.Rows) (caps : ℕ → ℕ)
    (each : ∀ t : Fin 28, 2 ≤ t.val → ∀ b, b < (if t.val+1 = 3 then 7 else 8) → ∀ i,
      fitsRow pairedPacked (t.val+1) (receiptFields base cuts rows p t) b i (limits t b i) = true)
    (loads : ∀ t : Fin 28, 2 ≤ t.val →
      _root_.Uniform2754.LightRowPlan.total (t.val+1) (limits t) ≤ caps (t.val+1) * 10^6)
    (room : receiptCheckAt (A := A) caps = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A := by
  have paid (t : Fin 28) (ht : 2 ≤ t.val) :=
    receipt_le_of_fits pairedPacked (t.val+1) (receiptFields base cuts rows p t)
      (limits t) (caps (t.val+1)) (each t ht) (loads t ht)
  apply terminal_of_computed_at (A := A) base cuts rows p
  have h2 : receiptFields base cuts rows p ⟨2, by decide⟩ = initialPayload p := by
    rw [receiptFields, if_pos rfl]
  have first : computedReceipt base cuts rows p 3 ≤ caps 3 := by
    rw [computedReceipt_three]
    have hp := paid ⟨2, by decide⟩ (by decide)
    rw [h2] at hp
    exact hp
  refine receiptCheckAt_of_limits (A := A) (computedReceipt base cuts rows p) caps first ?_ room
  intro j hj
  let t : Fin 28 := ⟨3+j, by omega⟩
  have lo : 3 ≤ t.val := Nat.le_add_right _ _
  have h := paid t (by omega)
  rw [receiptFields, if_neg (by omega)] at h
  change computedReceipt base cuts rows p (t.val+1) ≤ caps (t.val+1)
  rw [← computedReceipt_later base cuts rows p t lo]
  exact h

#print axioms terminal_of_row_limits_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

