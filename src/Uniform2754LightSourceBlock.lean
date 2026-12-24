import Uniform2754LightFirstPriceTile
import Uniform2754LightBudgetBlock

/-! UNTESTED. Keep the true first source for validity. Charge it
against the marked cache only after the six-stage chain is fixed. -/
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

structure SourceTiles (A : BankLoad) (t : Fin 28)
    (first : Window → ℕ) (last : Bool → Window → ℕ) : Prop where
  low : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ d, A.firstPriceTile t d first k x = true
  high : ∀ h, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ d,
    A.priceTile t d (fun F => F.last h) (last h) k x = true

theorem inputs_upper_first (G : FittedLoad) (t : Fin 28) (first : Window → ℕ)
    (last : Bool → Window → ℕ) :
    ({ ((G.upperSources G.first last).inputs t) with first := first } : TicketInputs) =
      (G.upperSources first last).inputs t := rfl

theorem SourceTiles.block {A : BankLoad} {t : Fin 28} {cap : ℕ}
    {first : Window → ℕ} {last : Bool → Window → ℕ}
    (ok : A.SourceTiles t first last) (lo : 2 ≤ t.val) (valid : (A.load t).Unpacked t)
    (total : (((A.load t).upperSources first last).inputs t).total t ≤ cap * 10^6) :
    BudgetBlock t.val (t.val+1) cap := by
  let F := (A.load t).upperSources (A.load t).first last
  have good : F.Unpacked t := valid.upper _ last (fun _ _ => le_rfl)
    (fun h => price_of_tiles A t (fun B => B.last h) (last h) (ok.high h))
  have le : (F.inputs t).total t ≤ (((A.load t).upperSources first last).inputs t).total t :=
    by
    rw [← inputs_upper_first (A.load t) t first last]
    exact TicketInputs.total_le_firstCache (F.inputs t) t first
      (A.firstCache_of_tiles t first ok.low)
  exact (localBudget_of_total (cap := cap) lo good (le.trans total)).block

#print axioms SourceTiles.block
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
