import Uniform2752LightPackedUnits
import Uniform2752LightTileData

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightSixBudget` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. The terminal comparison needs one shared pack, independent of the load and menu. No root matrix family or fit proofs are required. -/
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


open _root_.Uniform2754.LightRowPlan (Rows)

def packedRows (P : RootPack) (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ)
    (a : _root_.Uniform2754.LightRowPlan.Rows) : _root_.Uniform2754.LightRowPlan.Rows :=
  fun b i => if b = 0 then packedUnits P t i (F.base i 6) (hits i) else a b i

def packedBudget (P : RootPack) (p tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (base : Fin 28 → Fin 3 → ℕ → Menu) (data : Fin 28 → TileData) (q : ℕ) : ℕ :=
  if q = 3 then _root_.Uniform2754.LightRowPlan.cap 3
    (packedRows P (FittedLoad.three p) 2 hits (FittedLoad.storedUnits p tags hits))
  else if h : 4 ≤ q ∧ q ≤ 28 then
    let t : Fin 28 := ⟨q-1, by omega⟩
    let D := data t
    let F := D.load t (base t)
    _root_.Uniform2754.LightRowPlan.cap q (packedRows P F t D.hits (tileUnits F t D.hits D.bounds))
  else 0

theorem packedBudget_eq {P : RootPack} (ok : P.Valid) (p tags : Fin 3 → ℕ → Menu)
    (hits : Fin 3 → ℕ → ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu) (data : Fin 28 → TileData) :
    packedBudget P p tags hits base data = tileBudget p tags hits base data := by
  have first : packedRows P (FittedLoad.three p) 2 hits (FittedLoad.storedUnits p tags hits) =
      FittedLoad.storedUnits p tags hits := by
    funext b i
    by_cases h : b = 0
    · subst b
      exact packedUnits_eq ok (FittedLoad.three p) 2 hits (fun _ _ _ _ => 0) i
    · simp only [packedRows, if_neg h]
  have rest (F : FittedLoad) (t : Fin 28) (z : Fin 3 → ℕ → ℕ) (v : PrefixBounds) :
      packedRows P F t z (tileUnits F t z v) = tileUnits F t z v := by
    funext b i
    by_cases h : b = 0
    · subst b
      exact packedUnits_eq ok F t z v i
    · simp only [packedRows, if_neg h]
  funext q
  by_cases h : 4 ≤ q ∧ q ≤ 28
  · simp only [packedBudget, tileBudget, if_neg (show q ≠ 3 by omega), dif_pos h,
      rest, tileCap, Nat.sub_add_cancel (show 1 ≤ q by omega)]
  · simp only [packedBudget, tileBudget, dif_neg h, first, FittedLoad.storedCap]

#print axioms packedBudget_eq
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
