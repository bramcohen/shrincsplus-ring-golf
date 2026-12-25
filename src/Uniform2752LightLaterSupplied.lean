import Uniform2752LightCheckedBlock
import Uniform2754LightMarkedAllocation

/-! UNTESTED. A row proof does not depend on the proofs of any other rows or the table invariants. -/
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

structure LaterSupplied (t : Fin 28) (cuts : Thresholds) (base : Fin 3 → ℕ → Menu)
    (first : Window → ℕ) (last : Bool → Window → ℕ) (tags : FittedLoad.Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T W : FittedLoad.Arrivals)
    (a : ℕ → Fin 3 → ℕ) (cap : ℕ) : Prop where
  flight : 19 ≤ t.val → Reuse.Check grid cuts t
  low : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, (packedAt cuts 0 base t).FirstChoice t first k x
  high : ∀ h, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ d,
    (packedAt cuts 0 base t).priceTile t d (fun F => F.last h) (last h) k x = true
  invoices : ∀ i, ∃ V, (pricedLoad t cuts base first last).PairedInvoice t tags slots extra hits T i V
  tickets : ∀ i b, 1 ≤ b → b ≤ 6 → FittedLoad.TicketCheck
    ((pricedLoad t cuts base first last).markedInputs t tags slots extra b) t b i (T i b) (W i b)
  rows : ∀ b < 8, ∀ i,
    (pricedLoad t cuts base first last).markedRowCheck t hits T W b i (a b i) = true
  total : FittedLoad.markedAllocation a cap = true

theorem LaterSupplied.block {t : Fin 28} {cuts : Thresholds} {base : Fin 3 → ℕ → Menu}
    {first : Window → ℕ} {last : Bool → Window → ℕ} {tags : FittedLoad.Tags}
    {slots extra hits : Fin 3 → ℕ → ℕ} {T W : FittedLoad.Arrivals}
    {a : ℕ → Fin 3 → ℕ} {cap : ℕ}
    (ok : LaterSupplied t cuts base first last tags slots extra hits T W a cap)
    (lo : 3 ≤ t.val) : BudgetBlock t.val (t.val+1) cap :=
  block_of_ticket_checks t lo cuts ok.flight base first last ok.low ok.high cap tags slots extra hits T W
    ⟨ok.invoices, ok.tickets, FittedLoad.marked_paid (pricedLoad t cuts base first last) t
      tags slots extra hits T W a cap ok.rows ok.total⟩

#print axioms LaterSupplied.block
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
