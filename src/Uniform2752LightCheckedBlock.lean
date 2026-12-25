import Uniform2754LightTicketCheck
import Uniform2752LightPaidBlock

/-! UNTESTED. The source, the six continuation tables and the
eighteen prefix tickets can all be certified independently. -/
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

theorem block_of_ticket_checks (t : Fin 28) (lo : 3 ≤ t.val) (cuts : Thresholds)
    (flight : 19 ≤ t.val → Reuse.Check grid cuts t)
    (base : Fin 3 → ℕ → Menu) (first : Window → ℕ) (last : Bool → Window → ℕ)
    (low : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, (packedAt cuts 0 base t).FirstChoice t first k x)
    (high : ∀ h, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ d,
      (packedAt cuts 0 base t).priceTile t d (fun F => F.last h) (last h) k x = true)
    (cap : ℕ) (tags : FittedLoad.Tags) (slots extra hits : Fin 3 → ℕ → ℕ)
    (T W : FittedLoad.Arrivals)
    (checked :
      let F := pricedLoad t cuts base first last
      (∀ i, ∃ V, F.PairedInvoice t tags slots extra hits T i V) ∧
      (∀ i b, 1 ≤ b → b ≤ 6 → FittedLoad.TicketCheck
        (F.markedInputs t tags slots extra b) t b i (T i b) (W i b)) ∧
      ((List.range 24).map fun j =>
        F.markedUnits t tags slots extra hits T W (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum ≤
          cap * 10^6) :
    BudgetBlock t.val (t.val+1) cap := by
  apply block_of_paid_tiles t lo cuts flight base first last low high cap
  let F := pricedLoad t cuts base first last
  obtain ⟨certs, prices, total⟩ := checked
  refine (F.total_le_amounts t tags slots extra hits T W ?_ ?_).trans total
  · intro i
    obtain ⟨V, ok⟩ := certs i
    exact ok.limited
  · exact fun i b l h => (prices i b l h).bound

#print axioms block_of_ticket_checks
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
