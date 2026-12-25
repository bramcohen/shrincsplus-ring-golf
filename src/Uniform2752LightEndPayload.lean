import Uniform2752LightPackedPrices
import Uniform2754LightRootFromSlots

/-! UNTESTED. Read the certified tail fields both in ticket sums and at the root. The stream rows stay fixed. -/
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
  (EndRows EndChecks endTable endTable_eq StripFamily Payload fillStrips rootFields fromStrips)

variable (base : Fin 28 → Fin 3 → ℕ → Menu) (cuts : Fin 28 → Thresholds)
  (P : PackedPrices) (rows : LateRows (cachedTiles base cuts P.tagRows))
  (E : Fin 28 → Fin 3 → EndRows)

def EndsValid : Prop :=
  ∀ t : Fin 28, 3 ≤ t.val → ∀ i,
    EndChecks (t.val+1) i (seedStrips base cuts t i) (P.tagRows t i) (E t i)

def endFamily (t : Fin 28) (lo : 3 ≤ t.val) : StripFamily :=
  fun i k =>
    let f := endTable (t.val+1) i (seedStrips base cuts t i) (P.tagRows t i) (E t i)
    { directFamily base (cachedTiles base cuts P.tagRows) rows t lo i k with
      slots := f.slots
      extra := f.extra
      hits := f.hits }

theorem endFamily_eq (ok : EndsValid base cuts P E) (t : Fin 28) (lo : 3 ≤ t.val) :
    endFamily base cuts P rows E t lo =
      directFamily base (cachedTiles base cuts P.tagRows) rows t lo := by
  funext i k
  unfold endFamily
  rw [endTable_eq _ _ _ _ _ (ok t lo i)] <;> rfl

def endPayload (t : Fin 28) (lo : 3 ≤ t.val) : Payload :=
  let hits := fun i =>
    (endTable (t.val+1) i (seedStrips base cuts t i) (P.tagRows t i) (E t i)).hits
  fromStrips (t.val+1) (rootFields (rawFields (base t)) hits)
    (fillStrips (t.val+1) (endFamily base cuts P rows E t lo) (P.stripRows t))

theorem endPayload_eq (ok : EndsValid base cuts P E) (t : Fin 28) (lo : 3 ≤ t.val) :
    endPayload base cuts P rows E t lo =
      cachedPayload base cuts P.tagRows rows P.stripRows t := by
  have hits : (fun i =>
      (endTable (t.val+1) i (seedStrips base cuts t i) (P.tagRows t i) (E t i)).hits) =
      (cachedTiles base cuts P.tagRows t).hits := by
    funext i
    rw [endTable_eq _ _ _ _ _ (ok t lo i)] <;> rfl
  unfold endPayload cachedPayload
  rw [hits, directTotals, dif_pos lo, endFamily_eq base cuts P rows E ok t lo]

#print axioms endPayload_eq
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
