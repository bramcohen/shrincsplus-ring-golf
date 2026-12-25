import Uniform2752LightFitReceiptParts
import Uniform2754LightFitRootPrefix

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightFitRootIndep` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. The root fields of the receipt for later loads do not read the late rows or the initial menu. -/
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


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward.RoundedRates.Direct.Inverse.LeanBridge (binding)
open FittedLoad (Arrivals)
open _root_.Uniform2754.LightNumericBill (JointStrip TraceRows Strips)

open _root_.Uniform2754.LightNumericBill (fitsRow rootFields fromStrips)
open _root_.Uniform2754.LightRootRead (pairedPacked)

variable (base : Fin 28 → Fin 3 → ℕ → Menu) (cuts : Fin 28 → Thresholds)

/-- UNTESTED. Below index thirty-six `receiptFields` at a load `t.val >= 3` is `rootFields`, independent of the late rows and the initial menu. -/
theorem receiptFields_root (rows : LateRows (fittedTiles base cuts)) (p : Fin 3 → ℕ → Menu) (t : Fin 28) (h3 : 3 ≤ t.val)
    (i : Fin 3) (n : ℕ) (hn : n < 36) :
    receiptFields base cuts rows p t i n = rootFields (rawFields (base t)) (fittedTiles base cuts t).hits i n := by
  unfold receiptFields
  rw [if_neg (by omega)]
  unfold fromStrips
  rw [if_pos hn]

/-- UNTESTED. The root certificate of a later load does not depend on the late rows or the initial menu, so it can be verified before them. -/
theorem fitsRow_root_indep (rows rows' : LateRows (fittedTiles base cuts)) (p p' : Fin 3 → ℕ → Menu) (t : Fin 28)
    (h3 : 3 ≤ t.val) (i : Fin 3) (c : ℕ) :
    fitsRow pairedPacked (t.val+1) (receiptFields base cuts rows p t) 0 i c =
      fitsRow pairedPacked (t.val+1) (receiptFields base cuts rows' p' t) 0 i c := by
  apply _root_.Uniform2754.LightNumericBill.fitsRow_root_eq
  intro n hn
  rw [receiptFields_root base cuts rows p t h3 i n hn, receiptFields_root base cuts rows' p' t h3 i n hn]

#print axioms receiptFields_root
#print axioms fitsRow_root_indep
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
