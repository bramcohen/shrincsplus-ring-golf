import Uniform2752LightAutoStock
import Uniform2754LightPairedBroad

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightPairedStock` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. The automatic stock from the paired bank. `pairedClassBank i b` is `fullBank` (three pair
evaluations per slot block) at the width and block of the arrival kind, equal to `classBank`
(`pairedClassBank_eq`); `pairedAutoStock` is the stock built from it, equal to `autoStock`
(`pairedAutoStock_eq`), so `pairedAutoStock_valid` is `autoStock_valid`. No `sorry`. -/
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

open _root_.Uniform2754.LightMatrixBank
open Paired.RapidRank

def pairedClassBank (i : Fin 3) (b : ℕ) : Bank :=
  let a := kindAt (Event.width i) b
  fullBank (widthAt a) (blockAt a)

theorem pairedClassBank_eq (i : Fin 3) (b : ℕ) : pairedClassBank i b = classBank i b := by
  unfold pairedClassBank classBank
  exact fullBank_eq _ _

def pairedAutoStock (base : Fin 3 → ℕ → Menu) : Stock :=
  fun i b => FitMenu.computedSupply (pairedClassBank i b) (occupancyMenu base i b)

theorem pairedAutoStock_eq (base : Fin 3 → ℕ → Menu) : pairedAutoStock base = autoStock base := by
  funext i b
  unfold pairedAutoStock autoStock
  rw [pairedClassBank_eq]

theorem pairedAutoStock_valid (base : Fin 3 → ℕ → Menu) (q : ℕ) (t : Fin 28) (cuts : Thresholds)
    (first : Window → ℕ) (last : Bool → Window → ℕ) (i : Fin 3) :
    (pricedLoad t cuts base first last).MatrixStock q i (pairedAutoStock base i) := by
  rw [pairedAutoStock_eq]
  exact autoStock_valid base q t cuts first last i

#print axioms pairedClassBank_eq
#print axioms pairedAutoStock_eq
#print axioms pairedAutoStock_valid
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
