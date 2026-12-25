import Uniform2752LightFoldedStored
import Uniform2752LightLoadReceipts
import Uniform2752LightPayloadBridge
import Uniform2752LightFiniteBudget
import Uniform2752LightWidthFactorsBridge

/-! UNTESTED. Reduce the full plan test to a sum of independently checked load receipts. Neither widths nor rational weights are supplied. -/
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
  (Payload packBill fixedBill receipt receiptCheckAt budget_of_receipts_at)
open _root_.Uniform2754.LightWidthFactors (widthPair)

theorem plan_of_receipts_at (A : ℕ) {P : RootPack} (ok : P.Valid)
    (p tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (base : Fin 28 → Fin 3 → ℕ → Menu) (data : Fin 28 → TileData)
    (v : ℕ → Payload)
    (first : payloadSlice 3 (v 3) = payloadSlice 3 (packBill
      (pooledInputs 2 (FittedLoad.three p) hits
        (fun b i => (FittedLoad.storedRatioFolded p tags hits b i).1))))
    (later : ∀ t : Fin 28, 3 ≤ t.val →
      payloadSlice (t.val+1) (v (t.val+1)) = payloadSlice (t.val+1) (packBill
        (pooledInputs t ((data t).load t (base t)) (data t).hits
          (fun b i => tileTotal (t.val+1) ((data t).bounds b i)))))
    (c : ℕ → ℕ) (paid : ∀ q, 3 ≤ q → q ≤ 28 → receipt P q (v q) = c q) :
    loadPlanCheckAt (A := A) (tileBudget p tags hits base data) = receiptCheckAt A c := by
  simp only [FittedLoad.storedRatioFolded_eq] at first
  have hw (i : Fin 3) : widthPair i.val = widthWeight i := (widthWeight_fixed i).symm
  refine Eq.trans ?_ (budget_of_receipts_at A P v c paid)
  symm
  refine finite_budget_at A ok p tags hits base data (fun q => fixedBill q (v q)) ?_ ?_
  · exact payload_agree (w := fun i => widthPair i.val) hw 2 (FittedLoad.three p) hits
      (fun b i => (FittedLoad.storedRatio p tags hits b i).1) (v 3) first
  · intro t lo
    exact payload_agree (w := fun i => widthPair i.val) hw t ((data t).load t (base t))
      (data t).hits (fun b i => tileTotal (t.val+1) ((data t).bounds b i)) _ (later t lo)

#print axioms plan_of_receipts_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
