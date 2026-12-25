import Uniform2754LightRootPacked
import Uniform2754LightRootReadBridge
import Uniform2754LightSixCore
import Uniform2752LightCoreUnits

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightPackedUnits` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. The six packed values are independent of the load, starting count, width, occupancy bases and hit menu. -/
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


open _root_.Uniform2754.LightOriginFold (sixCore)
open _root_.Uniform2754.LightRecordCeiling

abbrev RootPack := _root_.Uniform2754.LightRootRead.Packed

theorem readsPacked {P : RootPack} (ok : P.Valid) (k : ℕ) : FitMenu.ReadsRoot P.read k := by
  intro s _ h t live
  rw [FitMenu.rootWord_eq_read]
  exact _root_.Uniform2754.LightRootRead.Packed.read_eq ok k s h t.val t.isLt live

def packedUnits (P : RootPack) (t : Fin 28) (i : Fin 3) (p : Menu) (hits : ℕ → ℕ) :=
  let q := t.val+1
  let u := Event.width i
  leastUnit (sixCore q u (16*radix 0) p hits P.read,
    u^q * (8 * Paired.Duty.Numeric.scale 0 q * H q)) (billWeight t i.val) (stagePair 0)

theorem packedUnits_eq {P : RootPack} (ok : P.Valid)
    (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ) (v : PrefixBounds) (i : Fin 3) :
    packedUnits P t i (F.base i 6) (hits i) = tileUnits F t hits v 0 i := by
  let K := FitMenu.laneKernel (Event.width i) 0 (F.base i 6) false false
  have tiles : ∀ k ≤ t.val+1, FitMenu.kernelTile (Event.width i) 0 (F.base i 6)
      false false K k 0 0 = true := by
    intro k _
    exact (FitMenu.kernelTile_iff _ _ _ _ _ _ _ _ _).mpr (fun _ _ _ _ => rfl)
  rw [tileUnits_root F t hits v i tiles le_rfl (fun _ _ _ _ => rfl)]
  simp only [packedUnits, coreUnits, FitMenu.sixCore_eq tiles (hits i) P.read (fun k _ => readsPacked ok k)]

#print axioms packedUnits_eq
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
