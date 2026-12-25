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

theorem numeric_tile (P : RootPack) (t : Fin 28) (F : FittedLoad)
    (hits : Fin 3 → ℕ → ℕ) (v : PrefixBounds) :
    _root_.Uniform2754.LightNumericBill.rows P (t.val+1) (tileBill t F hits v) =
      packedRows P F t hits (tileUnits F t hits v) := by
  funext b i
  by_cases zero : b = 0
  · subst b
    exact numeric_zero P t F hits (fun j a => tileTotal (t.val+1) (v j a)) i
  · simp only [_root_.Uniform2754.LightNumericBill.rows, _root_.Uniform2754.LightNumericBill.ratio,
      tileBill, billInputs, packedRows, tileUnits, tileRatio, if_neg zero]
    <;> rfl

#print axioms numeric_tile
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
