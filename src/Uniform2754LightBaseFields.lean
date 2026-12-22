import Uniform2754LightRootFields
import Uniform2754LightStripBridge

/-! UNTESTED. One finite check of the raw bases covers every tile using that menu. Load three additionally needs just its six positive amounts. -/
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
  (Payload Strips rootFields rootFields_eq threeFields threeFields_eq packBill fromStrips)

def BaseFields (raw : Payload) (p : Fin 3 → ℕ → Menu) : Prop :=
  ∀ i, ∀ g < 6, ∀ j < 2, raw i (2*g+j) = p i 6 g j

theorem three_payload {raw : Payload} {p : Fin 3 → ℕ → Menu} (ok : BaseFields raw p)
    (tags : Fin 3 → ℕ → Menu) (hits : Payload) (amount : ℕ → Fin 3 → ℕ)
    (paid : ∀ b, 1 ≤ b → b ≤ 6 → ∀ i,
      amount b i = (FittedLoad.storedRatioFolded p tags hits b i).1) :
    payloadSlice 3 (threeFields raw hits amount) = payloadSlice 3 (packBill
      (pooledInputs 2 (FittedLoad.three p) hits
        (fun b i => (FittedLoad.storedRatioFolded p tags hits b i).1))) := by
  funext i n
  refine threeFields_eq raw hits amount (pooledInputs 2 (FittedLoad.three p) hits
    (fun b i => (FittedLoad.storedRatioFolded p tags hits b i).1)) ?_ paid i n.val n.isLt
  intro j m hm
  rw [rootFields_eq raw hits (fun i => p i 6) ok, packBill, if_pos hm] <;> rfl

theorem TileData.payload {raw : Payload} {p : Fin 3 → ℕ → Menu} (D : TileData)
    (ok : BaseFields raw p) (t : Fin 28) (s : Strips)
    (paid : ∀ b, 1 ≤ b → b ≤ 7 → ∀ i, ∀ k ≤ t.val+1,
      stripTest (t.val+1) D.bounds s b i k = true) :
    payloadSlice (t.val+1) (fromStrips (t.val+1) (rootFields raw D.hits) s) =
      payloadSlice (t.val+1) (packBill (pooledInputs t (D.load t p) D.hits
        (fun b i => tileTotal (t.val+1) (D.bounds b i)))) := by
  refine strips_payload t (D.load t p) D.hits D.bounds (rootFields raw D.hits) s ?_ paid
  intro i n _
  exact rootFields_eq raw D.hits (fun i => p i 6) ok i n

#print axioms three_payload
#print axioms TileData.payload
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
