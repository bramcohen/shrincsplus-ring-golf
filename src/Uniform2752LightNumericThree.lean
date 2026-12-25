import Uniform2752LightNumericRows

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightNumericThree` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. Only the first seven stages enter the load-three cap. Its last charged row uses the base-independent interior price. -/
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


open FittedLoad (storedRatio storedUnits)
open _root_.Uniform2754.LightRowPlan (cap)
open _root_.Uniform2754.LightNumericBill (rows)

def threeBill (p tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ) :=
  billInputs 2 (FittedLoad.three p) hits (fun b i => (storedRatio p tags hits b i).1)

theorem numeric_three_row (P : RootPack) (p tags : Fin 3 → ℕ → Menu)
    (hits : Fin 3 → ℕ → ℕ) (b : ℕ) (hb : b < 7) (i : Fin 3) :
    _root_.Uniform2754.LightNumericBill.rows P 3 (threeBill p tags hits) b i =
      packedRows P (FittedLoad.three p) 2 hits (storedUnits p tags hits) b i := by
  by_cases zero : b = 0
  · subst b
    exact numeric_zero P 2 (FittedLoad.three p) hits
      (fun j a => (storedRatio p tags hits j a).1) i
  by_cases last : b = 6
  · subst b
    rfl
  · simp only [_root_.Uniform2754.LightNumericBill.rows, _root_.Uniform2754.LightNumericBill.ratio, threeBill, billInputs,
      packedRows, storedUnits, storedRatio, if_neg zero, if_neg last, if_neg (show b ≠ 7 by omega)]
    <;> rfl

theorem numeric_three (P : RootPack) (p tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ) :
    _root_.Uniform2754.LightRowPlan.cap 3 (_root_.Uniform2754.LightNumericBill.rows P 3 (threeBill p tags hits)) =
      _root_.Uniform2754.LightRowPlan.cap 3 (packedRows P (FittedLoad.three p) 2 hits (storedUnits p tags hits)) := by
  unfold _root_.Uniform2754.LightRowPlan.cap
  apply congrArg (fun z : ℕ => (z + 10^6 - 1) / 10^6)
  unfold _root_.Uniform2754.LightRowPlan.total
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have bound : j < 21 := List.mem_range.mp hj
  exact numeric_three_row P p tags hits (j/3) (by omega) _

#print axioms numeric_three
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
