import Uniform2752LightThreeUnits
import Uniform2754LightSparseFold

/-! UNTESTED. The load-three stored ratios for stages one through five from the division-free sparse pass.
`middleChargeFolded` is `middleCharge` with `foldedSparse` in place of `sparsePass`; `storedRatioFolded` is
`storedRatio` with it; `middleChargeFolded_eq` and `storedRatioFolded_eq` show they are equal, and
`storedUnitsFolded` / `storedUnitsFolded_eq` give the least units from them. No `sorry`. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def middleChargeFolded (b : ℕ) (i : Fin 3) (p : Menu) :=
  let A := (three sixBase).inputs 2
  let u := Event.width i
  (prefixAmount 3 (A.ordinary i (b-1)) (A.wild i (b-1))
    (FitMenu.foldedSparse u b 3 p false false),
    2^192 * advanceUnit u b 3 (H 3))

theorem middleChargeFolded_eq (b : ℕ) (i : Fin 3) (p : Menu) :
    middleChargeFolded b i p = middleCharge b i p := by
  simp only [middleChargeFolded, middleCharge, FitMenu.foldedSparse_eq]

def storedRatioFolded (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (b : ℕ) (i : Fin 3) : ℕ × ℕ :=
  let u := Event.width i
  if b = 0 then
    (rootSparse u (rootMenu ((three base).base i 6) (hits i)), u^3 * advanceUnit u 0 3 (H 3))
  else if b = 6 then threeRatioSix sixBase i
  else middleChargeFolded b i (threeStored base tags i (6-b))

theorem storedRatioFolded_eq (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (b : ℕ) (i : Fin 3) :
    storedRatioFolded base tags hits b i = storedRatio base tags hits b i := by
  unfold storedRatioFolded storedRatio
  simp only [middleChargeFolded_eq]

def storedUnitsFolded (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (b : ℕ) (i : Fin 3) :=
  leastUnit (storedRatioFolded base tags hits b i) (billWeight 2 i.val) (stagePair b)

theorem storedUnitsFolded_eq (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ) :
    storedUnitsFolded base tags hits = storedUnits base tags hits := by
  funext b i
  unfold storedUnitsFolded storedUnits
  rw [storedRatioFolded_eq]

#print axioms middleChargeFolded_eq
#print axioms storedRatioFolded_eq
#print axioms storedUnitsFolded_eq
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
