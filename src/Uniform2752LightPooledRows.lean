import Uniform2752LightWidthWeight
import Uniform2752LightFixedInputsBridge
import Uniform2754LightBillSupport

/-! UNTESTED. Changing the representation of the weight leaves both the stage ratio and the exact rounded amount unchanged. -/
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


open _root_.Uniform2754.LightNumericBill (rows fixedInputs charge_cross Agree)

def pooledInputs (t : Fin 28) (F : FittedLoad) (hits : Fin 3 → ℕ → ℕ)
    (amount : ℕ → Fin 3 → ℕ) : BillInputs :=
  fixedInputs (pooledWeight t) (fun i => F.base i 6) hits amount

theorem pooledRows_eq (P : RootPack) (t : Fin 28) (F : FittedLoad)
    (hits : Fin 3 → ℕ → ℕ) (amount : ℕ → Fin 3 → ℕ) :
    _root_.Uniform2754.LightNumericBill.rows P (t.val+1) (pooledInputs t F hits amount) =
      _root_.Uniform2754.LightNumericBill.rows P (t.val+1) (billInputs t F hits amount) := by
  rw [fixedInputs_eq]
  funext b i
  have right : 0 < (billWeight t i.val).2 := by
    rw [billWeight, dif_pos i.isLt]
    exact (Load.commonPrice i t * Load.unitCap i * 10^6).den_pos
  exact charge_cross (_root_.Uniform2754.LightNumericBill.ratio P (t.val+1)
    (pooledInputs t F hits amount) b i) (pooledWeight t i) (billWeight t i.val) b
    (widthScale i).den_pos right (pooledWeight_cross t i)

theorem pooledCap_eq (P : RootPack) (t : Fin 28) (F : FittedLoad)
    (hits : Fin 3 → ℕ → ℕ) (amount : ℕ → Fin 3 → ℕ) (A : BillInputs)
    (ok : Agree (t.val+1) A (pooledInputs t F hits amount)) :
    _root_.Uniform2754.LightRowPlan.cap (t.val+1) (_root_.Uniform2754.LightNumericBill.rows P (t.val+1) A) =
      _root_.Uniform2754.LightRowPlan.cap (t.val+1) (_root_.Uniform2754.LightNumericBill.rows P (t.val+1) (billInputs t F hits amount)) := by
  rw [ok.cap_eq P, pooledRows_eq]

#print axioms pooledCap_eq
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
