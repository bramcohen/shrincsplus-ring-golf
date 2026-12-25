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

theorem packedRows_zero (P : RootPack) (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ)
    (a : _root_.Uniform2754.LightRowPlan.Rows) (i : Fin 3) :
    packedRows P F t hits a 0 i = packedUnits P t i (F.base i 6) (hits i) := by
  unfold packedRows
  exact if_pos rfl

theorem packedRows_ne (P : RootPack) (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ)
    (a : _root_.Uniform2754.LightRowPlan.Rows) (b : ℕ) (h : ¬ b = 0) (i : Fin 3) :
    packedRows P F t hits a b i = a b i := by
  unfold packedRows
  exact if_neg h

theorem tileRatio_zero_three (p : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ) (v : PrefixBounds)
    (tags : Fin 3 → ℕ → Menu) (i : Fin 3) :
    FittedLoad.storedRatio p tags hits 0 i = tileRatio (FittedLoad.three p) 2 hits v 0 i := by
  rw [FittedLoad.storedRatio_zero]
  dsimp only [tileRatio]
  try rw [if_pos rfl]
  exact Prod.ext ((FittedLoad.ticketRoot_eq_sparse _ _).symm.trans
    (FittedLoad.ticketRoot_eq_sparseQ _ _ _)) rfl

theorem packedRows_first {P : RootPack} (ok : P.Valid) (p tags : Fin 3 → ℕ → Menu)
    (hits : Fin 3 → ℕ → ℕ) :
    packedRows P (FittedLoad.three p) 2 hits (FittedLoad.storedUnits p tags hits) =
      FittedLoad.storedUnits p tags hits := by
  funext b i
  by_cases h : b = 0
  · subst h
    rw [packedRows_zero, packedUnits_eq ok (FittedLoad.three p) 2 hits (fun _ _ _ _ => 0) i]
    unfold tileUnits FittedLoad.storedUnits
    rw [tileRatio_zero_three p hits (fun _ _ _ _ => 0) tags i]
  · rw [packedRows_ne P _ _ _ _ b h]

#print axioms packedRows_first

theorem packedRows_rest {P : RootPack} (ok : P.Valid) (F : FittedLoad) (t : Fin 28)
    (z : Fin 3 → ℕ → ℕ) (v : PrefixBounds) :
    packedRows P F t z (tileUnits F t z v) = tileUnits F t z v := by
  funext b i
  by_cases h : b = 0
  · subst h
    rw [packedRows_zero, packedUnits_eq ok F t z v i]
  · rw [packedRows_ne P _ _ _ _ b h]

#print axioms packedRows_rest

theorem packedBudget_eq {P : RootPack} (ok : P.Valid) (p tags : Fin 3 → ℕ → Menu)
    (hits : Fin 3 → ℕ → ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu) (data : Fin 28 → TileData) :
    packedBudget P p tags hits base data = tileBudget p tags hits base data := by
  funext q
  by_cases h3 : q = 3
  · subst h3
    unfold packedBudget tileBudget
    rw [if_pos rfl, if_pos rfl, packedRows_first ok p tags hits]
    try rfl
  · by_cases h : 4 ≤ q ∧ q ≤ 28
    · unfold packedBudget tileBudget
      rw [if_neg h3, if_neg h3, dif_pos h, dif_pos h]
      try dsimp only
      rw [packedRows_rest ok, tileCap, Nat.sub_add_cancel (show 1 ≤ q by omega)]
    · unfold packedBudget tileBudget
      rw [if_neg h3, if_neg h3, dif_neg h, dif_neg h]

#print axioms packedBudget_eq
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
