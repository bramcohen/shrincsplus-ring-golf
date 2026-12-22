import Uniform2754LightCoreUnits
import Uniform2754LightTileData

/-! UNTESTED. Use a shared bank of root matrices for the separate load-three schedule and the ordinary tile schedule. Only the first row changes evaluator. -/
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

structure RootBank where
  base : Fin 3 → Menu
  top : ℕ
  lanes : Fin 3 → FitMenu.LaneTable

def RootBank.Valid (B : RootBank) : Prop :=
  ∀ i, ∀ k ≤ B.top, FitMenu.kernelTile (Event.width i) 0 (B.base i)
    false false (B.lanes i) k 0 0 = true

def RootBank.Fits (B : RootBank) (F : FittedLoad) (t : Fin 28) : Prop :=
  t.val+1 ≤ B.top ∧ ∀ i, ∀ g < 6, ∀ j < 2, B.base i g j = F.base i 6 g j

def RootBank.replace (B : RootBank) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ) (a : Rows) : Rows :=
  fun b i => if b = 0 then coreUnits t i (hits i) (B.lanes i) else a b i

theorem RootBank.tile {B : RootBank} (ok : B.Valid) {F : FittedLoad} {t : Fin 28}
    (fits : B.Fits F t) (hits : Fin 3 → ℕ → ℕ) (v : PrefixBounds) :
    B.replace t hits (tileUnits F t hits v) = tileUnits F t hits v := by
  funext b i
  by_cases h : b = 0
  · subst b
    exact (tileUnits_root F t hits v i (ok i) fits.1 (fits.2 i)).symm
  · simp only [RootBank.replace, if_neg h]

theorem RootBank.three {B : RootBank} (ok : B.Valid) {p : Fin 3 → ℕ → Menu}
    (fits : B.Fits (FittedLoad.three p) 2) (tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ) :
    B.replace 2 hits (FittedLoad.storedUnits p tags hits) = FittedLoad.storedUnits p tags hits := by
  funext b i
  by_cases h : b = 0
  · subst b
    exact (tileUnits_root (FittedLoad.three p) 2 hits (fun _ _ _ _ => 0) i
      (ok i) fits.1 (fits.2 i)).symm
  · simp only [RootBank.replace, if_neg h]

#print axioms RootBank.tile
#print axioms RootBank.three
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
