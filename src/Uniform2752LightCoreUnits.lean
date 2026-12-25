import Uniform2754LightCancelUnit
import Uniform2754LightRootCoreShared
import Uniform2752LightTileUnits

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightCoreUnits` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. The stage-zero rate denominator occurs to the same power in both entries. Cancel it before computing the least charge. -/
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
open _root_.Uniform2754.LightOriginFold (core)

def coreUnits (t : Fin 28) (i : Fin 3) (hits : ℕ → ℕ) (K : FitMenu.LaneTable) :=
  let q := t.val+1
  let u := Event.width i
  leastUnit (core q u (16*radix 0) (fun g d => hits (4*g+d)) (fun k => K k 0 0),
    u^q * (8 * Paired.Duty.Numeric.scale 0 q * H q)) (billWeight t i.val) (stagePair 0)

theorem tileUnits_root {top : ℕ} {base : Menu} {K : FitMenu.LaneTable}
    (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ) (v : PrefixBounds) (i : Fin 3)
    (ok : ∀ k ≤ top, FitMenu.kernelTile (Event.width i) 0 base false false K k 0 0 = true)
    (size : t.val+1 ≤ top) (same : ∀ g < 6, ∀ j < 2, base g j = F.base i 6 g j) :
    tileUnits F t hits v 0 i = coreUnits t i (hits i) K := by
  have hd : 0 < den (Event.width i) 0 := by fin_cases i <;> decide
  simp only [tileUnits, tileRatio, if_pos rfl, ↓reduceIte, coreUnits,
    FitMenu.rootCore_shared ok (t.val+1) size (F.base i 6) (hits i) same, advanceUnit]
  rw [Nat.mul_left_comm ((Event.width i)^(t.val+1)) ((den (Event.width i) 0)^(t.val+1))]
  exact leastUnit_cancel _ _ _ _ _ (Nat.pow_pos hd)

#print axioms tileUnits_root
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
