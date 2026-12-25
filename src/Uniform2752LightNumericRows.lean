import Uniform2754LightNumericBill
import Uniform2752LightSixBudget

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightNumericRows` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. A later load needs only the 21 interior numerators and the root menu inputs in addition to fixed rates and weights. -/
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


open _root_.Uniform2754.LightRecordCeiling

abbrev BillInputs := _root_.Uniform2754.LightNumericBill.Inputs

def billInputs (t : Fin 28) (F : FittedLoad) (hits : Fin 3 → ℕ → ℕ)
    (amount : ℕ → Fin 3 → ℕ) : BillInputs where
  width := Event.width
  rate := fun i b => den (Event.width i) b
  radix16 := fun b => 16*radix b
  weight := fun i => billWeight t i.val
  base := fun i => F.base i 6
  hits := hits
  amount := amount

theorem numeric_zero (P : RootPack) (t : Fin 28) (F : FittedLoad) (hits : Fin 3 → ℕ → ℕ)
    (amount : ℕ → Fin 3 → ℕ) (i : Fin 3) :
    _root_.Uniform2754.LightNumericBill.rows P (t.val+1) (billInputs t F hits amount) 0 i =
      packedUnits P t i (F.base i 6) (hits i) := by
  simp only [_root_.Uniform2754.LightNumericBill.rows, _root_.Uniform2754.LightNumericBill.ratio,
    if_pos rfl, ↓reduceIte, billInputs, _root_.Uniform2754.LightOriginFold.packedFold_eq]
  <;> rfl

def tileBill (t : Fin 28) (F : FittedLoad) (hits : Fin 3 → ℕ → ℕ) (v : PrefixBounds) :=
  billInputs t F hits (fun b i => tileTotal (t.val+1) (v b i))

theorem bill_charge (x w : ℕ × ℕ) (b : ℕ) :
    _root_.Uniform2754.LightNumericBill.charge x w b = leastUnit x w (stagePair b) := rfl

theorem bill_factor (u b q : ℕ) :
    (den u b)^q * _root_.Uniform2754.LightNumericBill.factor q (16*radix b) =
      advanceUnit u b q (H q) := rfl

theorem bill_ratio_ne (P : RootPack) (t : Fin 28) (F : FittedLoad) (hits : Fin 3 → ℕ → ℕ)
    (v : PrefixBounds) (b : ℕ) (zero : ¬ b = 0) (i : Fin 3) :
    _root_.Uniform2754.LightNumericBill.ratio P (t.val+1) (tileBill t F hits v) b i =
      tileRatio F t hits v b i := by
  unfold _root_.Uniform2754.LightNumericBill.ratio tileRatio
  rw [if_neg zero, if_neg zero]
  refine Prod.ext rfl ?_
  show (if b = 7 then 2^(192+144) else 2^192 * ((den (Event.width i) b)^(t.val+1) *
      _root_.Uniform2754.LightNumericBill.factor (t.val+1) (16*radix b))) =
    (if b = 7 then 2^(192+144) else 2^192 * advanceUnit (Event.width i) b (t.val+1) (H (t.val+1)))
  by_cases h7 : b = 7
  · rw [if_pos h7, if_pos h7]
  · rw [if_neg h7, if_neg h7, bill_factor]

theorem numeric_tile_ne (P : RootPack) (t : Fin 28) (F : FittedLoad) (hits : Fin 3 → ℕ → ℕ)
    (v : PrefixBounds) (b : ℕ) (zero : ¬ b = 0) (i : Fin 3) :
    _root_.Uniform2754.LightNumericBill.rows P (t.val+1) (tileBill t F hits v) b i =
      tileUnits F t hits v b i := by
  have h : _root_.Uniform2754.LightNumericBill.rows P (t.val+1) (tileBill t F hits v) b i =
      _root_.Uniform2754.LightNumericBill.charge
        (_root_.Uniform2754.LightNumericBill.ratio P (t.val+1) (tileBill t F hits v) b i)
        (billWeight t i.val) b := rfl
  rw [h, bill_charge, bill_ratio_ne P t F hits v b zero i]
  rfl

theorem numeric_tile (P : RootPack) (t : Fin 28) (F : FittedLoad)
    (hits : Fin 3 → ℕ → ℕ) (v : PrefixBounds) :
    _root_.Uniform2754.LightNumericBill.rows P (t.val+1) (tileBill t F hits v) =
      packedRows P F t hits (tileUnits F t hits v) := by
  funext b i
  by_cases zero : b = 0
  · subst b
    rw [packedRows_zero]
    exact numeric_zero P t F hits (fun j a => tileTotal (t.val+1) (v j a)) i
  · rw [packedRows_ne P _ _ _ _ b zero]
    exact numeric_tile_ne P t F hits v b zero i

#print axioms bill_charge
#print axioms bill_factor
#print axioms bill_ratio_ne
#print axioms numeric_tile_ne
#print axioms numeric_tile
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
