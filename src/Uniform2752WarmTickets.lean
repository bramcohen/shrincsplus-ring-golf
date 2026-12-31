import Uniform2752WarmProduct
import Uniform2754ChainWarmProofTraceFinal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Bulk
namespace Tickets
open Forward.RoundedRates
set_option autoImplicit false

def WarmTail (q : ℕ) (delta : Fin 28 → ℚ) :=
  ∀ i : Fin 28, q < i.val+1 →
    ∃ K : Local, Forward.warmInvoice (2^500) i K ≤ groupedCaps i + delta i

theorem ticket_iff (i : Fin 28) (hi : 3 ≤ i.val+1) (v : ℚ) :
    Tight.Witness (2^500) i v ↔
      ∃ K : Local, Forward.warmInvoice (2^500) i K ≤ v := by
  simp only [Tight.Witness, Forward.warm_invoice (2^500) i hi]

theorem apply_tail {q : ℕ} {price : ℚ} (hq : 2 ≤ q) (funded : Funded q price)
    (now : Current) {E : LossDeck} (due : Due guide E) (delta : Fin 28 → ℚ)
    (zero : ∀ i : Fin 28, i.val+1 ≤ q → delta i = 0) (tail : WarmTail q delta) :
    (∑ i : Fin 26, retainedAt i) ≤ price + (∑ i, delta i) + dutyPrice E + 123/1000 :=
  funded now due delta zero fun i hi =>
    (ticket_iff i (by omega) _).mpr (tail i hi)

def adjustment (q : ℕ) (D : Books) (K : GridInvoice.WidthPolicy) (Y : GridInvoice.Values)
    (i : Fin 28) : ℚ :=
  if i.val+1 ≤ q then 0 else GridInvoice.line D K Y i - groupedCaps i

theorem grid_tail (q : ℕ) (hq : 4 ≤ q) {D : Books} (ok : Correct D)
    {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values} (good : GridInvoice.Accepted D K Y) :
    WarmTail q (adjustment q D K Y) := by
  intro i hi
  rw [adjustment, if_neg (by omega), add_comm (groupedCaps i), sub_add_cancel]
  exact (ticket_iff i (by omega) _).mp (GridInvoice.witness ok good i (by omega))

theorem grid_paid {q : ℕ} {price : ℚ} (hq : 4 ≤ q) (funded : Funded q price)
    (now : Current) {E : LossDeck} (due : Due guide E)
    {D : Books} (ok : Correct D) {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted D K Y) :
    (∑ i : Fin 26, retainedAt i) ≤
      price + (∑ i, adjustment q D K Y i) + dutyPrice E + 123/1000 :=
  apply_tail (by omega) funded now due (adjustment q D K Y) (fun i h => by rw [adjustment, if_pos h]) (grid_tail q hq ok good)

#print axioms ticket_iff
#print axioms apply_tail
#print axioms grid_tail
#print axioms grid_paid
end Tickets
end Bulk
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
