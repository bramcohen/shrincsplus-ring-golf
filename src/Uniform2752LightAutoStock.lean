import Uniform2754LightDerivedBank
import Uniform2754LightComputedSupply
import Uniform2752LightStockRow

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightAutoStock` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. For source-size constrained rows, derive the bank and both continuations from the positive base menu. No matrix literals or tile witnesses are required. -/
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

def classBank (i : Fin 3) (b : ℕ) : Bank :=
  let a := kindAt (Event.width i) b
  derivedBank (widthAt a) (blockAt a)

theorem classBank_valid (i : Fin 3) (b q : ℕ) :
    FitMenu.MatrixValid (Event.width i) b q (classBank i b) :=
  fun n _ e _ => derived_split _ _ e (n-e)

def occupancyMenu (base : Fin 3 → ℕ → Menu) (i : Fin 3) (b : ℕ) : Menu :=
  fun g j => max 1 (base i (6-b) g j)

def autoStock (base : Fin 3 → ℕ → Menu) : Stock :=
  fun i b => FitMenu.computedSupply (classBank i b) (occupancyMenu base i b)

theorem autoStock_valid (base : Fin 3 → ℕ → Menu) (q : ℕ) (t : Fin 28) (cuts : Thresholds)
    (first : Window → ℕ) (last : Bool → Window → ℕ) (i : Fin 3) :
    (pricedLoad t cuts base first last).MatrixStock q i (autoStock base i) :=
  fun b _ _ => (classBank_valid i b q).computed (occupancyMenu base i b)

theorem StockRow.withoutTables {t : Fin 28} {cuts : Thresholds} {base : Fin 3 → ℕ → Menu}
    {first : Window → ℕ} {last : Bool → Window → ℕ} {tags : FittedLoad.Tags}
    {slots extra hits : Fin 3 → ℕ → ℕ} {T : FittedLoad.Arrivals}
    {a : ℕ → Fin 3 → ℕ} {cap : ℕ}
    (row : StockRow t cuts base first last tags slots extra hits T (autoStock base) a cap)
    (lo : 3 ≤ t.val) : BudgetBlock t.val (t.val+1) cap :=
  (row.supplied (autoStock_valid base (t.val+1) t cuts first last) le_rfl).block lo

#print axioms StockRow.withoutTables
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
