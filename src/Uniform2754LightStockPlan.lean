import Uniform2754LightStockTests
import Uniform2754LightSuppliedPlan

/-! UNTESTED. Several loads can select the same checked stock. The selector need only respect its maximum load, and source choices remain local to each row. -/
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

theorem supplied_of_stocks {ι : Type} (cap : ℕ → ℕ)
    (base : ι → Fin 3 → ℕ → Menu) (S : ι → Stock) (limit : ι → ℕ)
    (pick : Fin 28 → ι)
    (tests : ∀ j, ∃ headBank : Fin 3 → Bank, ∃ rest : Bank,
      StockTests (limit j) (base j) (S j) headBank rest)
    (size : ∀ t : Fin 28, 3 ≤ t.val → t.val+1 ≤ limit (pick t))
    (three : ∃ p tags hits a, FittedLoad.ThreeSupplied p tags hits a (cap 3))
    (rows : ∀ t : Fin 28, 3 ≤ t.val → ∃ cuts first last tags slots extra hits T a,
      StockRow t cuts (base (pick t)) first last tags slots extra hits T (S (pick t)) a (cap (t.val+1)))
    (room : loadPlanCheck cap = true) : SuppliedPlan cap := by
  refine ⟨three, ?_, room⟩
  intro t lo
  obtain ⟨cuts, first, last, tags, slots, extra, hits, T, a, row⟩ := rows t lo
  obtain ⟨_, _, checked⟩ := tests (pick t)
  exact ⟨cuts, base (pick t), first, last, tags, slots, extra, hits, T, _, a,
    row.supplied (checked.valid t cuts first last) (size t lo)⟩

#print axioms supplied_of_stocks
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
