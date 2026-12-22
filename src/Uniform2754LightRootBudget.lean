import Uniform2754LightRootBank

/-! UNTESTED. The budget test can use one root bank per menu family. The bank key is the billed load, including the separate schedule at three. -/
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


open _root_.Uniform2754.LightRowPlan (cap)

def rootBudget (B : ℕ → RootBank) (p tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (base : Fin 28 → Fin 3 → ℕ → Menu) (data : Fin 28 → TileData) (q : ℕ) : ℕ :=
  if q = 3 then _root_.Uniform2754.LightRowPlan.cap 3 ((B 3).replace 2 hits (FittedLoad.storedUnits p tags hits))
  else if h : 4 ≤ q ∧ q ≤ 28 then
    let t : Fin 28 := ⟨q-1, by omega⟩
    let D := data t
    _root_.Uniform2754.LightRowPlan.cap q ((B q).replace t D.hits (tileUnits (D.load t (base t)) t D.hits D.bounds))
  else 0

theorem rootBudget_eq (B : ℕ → RootBank) (p tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (base : Fin 28 → Fin 3 → ℕ → Menu) (data : Fin 28 → TileData)
    (valid : ∀ q, 3 ≤ q → q ≤ 28 → (B q).Valid)
    (start : (B 3).Fits (FittedLoad.three p) 2)
    (later : ∀ t : Fin 28, 3 ≤ t.val → (B (t.val+1)).Fits ((data t).load t (base t)) t) :
    rootBudget B p tags hits base data = tileBudget p tags hits base data := by
  funext q
  by_cases three : q = 3
  · subst q
    rw [rootBudget, if_pos rfl, RootBank.three (valid 3 le_rfl (by decide)) start] <;> rfl
  by_cases active : 4 ≤ q ∧ q ≤ 28
  · let t : Fin 28 := ⟨q-1, by omega⟩
    have idx : q = t.val+1 := by simp only [t]; omega
    have lo : 3 ≤ t.val := by omega
    rw [idx, tileBudget_later _ _ _ _ _ t lo, rootBudget, if_neg (show t.val+1 ≠ 3 by omega),
      dif_pos (show 4 ≤ t.val+1 ∧ t.val+1 ≤ 28 by omega)]
    change _root_.Uniform2754.LightRowPlan.cap (t.val+1) ((B (t.val+1)).replace t (data t).hits
      (tileUnits ((data t).load t (base t)) t (data t).hits (data t).bounds)) = _
    rw [RootBank.tile (valid (t.val+1) (by omega) (by omega)) (later t lo)] <;> rfl
  · simp only [rootBudget, tileBudget, if_neg three, dif_neg active]

#print axioms rootBudget_eq
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
