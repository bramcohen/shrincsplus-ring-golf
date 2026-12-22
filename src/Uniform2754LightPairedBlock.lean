import Uniform2754LightPairedInvoice
import Uniform2754LightSourceBlock

/-! UNTESTED. Only the source tiles see the packed bank. The invoice
proof can be built independently from the three stored source prices. -/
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

def pricedLoad (t : Fin 28) (cuts : Thresholds) (base : Fin 3 → ℕ → Menu)
    (first : Window → ℕ) (last : Bool → Window → ℕ) : FittedLoad where
  cuts := if t.val ≤ 18 then settingsAt t else cuts
  first := first
  last := last
  base := fun i m g j => max 1 (base i m g j)

theorem block_of_paired (t : Fin 28) (lo : 3 ≤ t.val) (cuts : Thresholds)
    (flight : 19 ≤ t.val → Reuse.Check grid cuts t)
    (base : Fin 3 → ℕ → Menu) (first : Window → ℕ) (last : Bool → Window → ℕ)
    (source : (packedAt cuts 0 base t).SourceTiles t first last)
    (cap : ℕ) (tags : FittedLoad.Tags) (slots extra hits : Fin 3 → ℕ → ℕ)
    (T W : FittedLoad.Arrivals)
    (checked :
      let F := pricedLoad t cuts base first last
      (∀ i, ∃ V, F.PairedInvoice t tags slots extra hits T i V) ∧
      (∀ i b, 1 ≤ b → b ≤ 6 →
        FitMenu.MarkedWeights (Event.width i) b (t.val+1)
          ((F.markedInputs t tags slots extra b).menus i (6-b)) (W i b)) ∧
      ((List.range 24).map fun j =>
        F.markedUnits t tags slots extra hits T W (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum ≤
          cap * 10^6) :
    BudgetBlock t.val (t.val+1) cap := by
  refine source.block (cap := cap) (by omega) (packedAt_valid cuts 0 base t flight) ?_
  let F := pricedLoad t cuts base first last
  change (F.inputs t).total t ≤ cap * 10^6
  obtain ⟨invoice, weights, total⟩ := checked
  refine (F.total_le_limited t tags slots extra hits T W ?_ weights).trans total
  intro i
  obtain ⟨V, ok⟩ := invoice i
  exact ok.limited

#print axioms block_of_paired
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
