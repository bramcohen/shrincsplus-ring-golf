import Uniform2754LightFirstChoice
import Uniform2754LightPairedBlock

/-! UNTESTED. The invoice only refers to the stored prices. Each
source tile may choose a different depth and evaluation strategy. -/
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

theorem block_of_paid_tiles (t : Fin 28) (lo : 3 ≤ t.val) (cuts : Thresholds)
    (flight : 19 ≤ t.val → Reuse.Check grid cuts t)
    (base : Fin 3 → ℕ → Menu) (first : Window → ℕ) (last : Bool → Window → ℕ)
    (low : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, (packedAt cuts 0 base t).FirstChoice t first k x)
    (high : ∀ h, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ d,
      (packedAt cuts 0 base t).priceTile t d (fun F => F.last h) (last h) k x = true)
    (cap : ℕ) (total : ((pricedLoad t cuts base first last).inputs t).total t ≤ cap * 10^6) :
    BudgetBlock t.val (t.val+1) cap := by
  let A := packedAt cuts 0 base t
  let F := (A.load t).upperSources (A.load t).first last
  have valid := packedAt_valid cuts 0 base t flight
  have good : F.Unpacked t := valid.upper (A.load t).first last (fun _ _ => le_rfl)
    (fun h => price_of_tiles A t (fun B => B.last h) (last h) (high h))
  have paid : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      (F.inputs t).paidTile (t.val+1) first k x = true :=
    fun k hk x hx => (low k hk x hx).paid
  have le : (F.inputs t).total t ≤ ((pricedLoad t cuts base first last).inputs t).total t :=
    TicketInputs.total_le_paid (F.inputs t) t first paid
  exact (localBudget_of_total (t := t) (cap := cap) (by omega) good (le.trans total)).block

#print axioms block_of_paid_tiles
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
