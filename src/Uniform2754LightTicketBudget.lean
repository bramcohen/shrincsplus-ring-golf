import Uniform2754LightLargeTickets
import Uniform2754LightTicketBill
import Uniform2754LightSmallLoads

/-! UNTESTED. The exact same prefix counts supply storage, ticket
prices and the ceiling. At loads below three the invoice is zero. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open PhysicalSum.ChainRim.Temperature (Current)
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace TicketInputs

structure Valid (A : TicketInputs) (t : Fin 28) (cuts : Thresholds)
    (Z : Bool → Window → ℕ) : Prop where
  first : FirstSource (t.val+1) A.first
  terminal : TerminalSource (t.val+1) Z
  price : ∀ i, TerminalPrice (t.val+1) (A.menus i 0) Z
  step : ∀ i, ∀ m < 6, Stage (Event.width i) (7-(m+1)) (t.val+1)
    (A.menus i (m+1)) (A.menus i m)
  prefixes : ∀ i : Fin 3, ∀ j ≤ 6, ∀ k ≤ t.val+1, prefixSlice (t.val+1) k
    (Reuse.prescribed grid (Event.width i) (t.val+1) (cuts i t).1 (cuts i t).2 j)
    (A.ordinary i j) (A.wild i j) = true
  saved : t.val ≤ 18 → cuts = settingsAt t
  flight : 19 ≤ t.val → Reuse.Check grid cuts t
  fits : 19 ≤ t.val → ∀ (i : Fin 3) (j : Fin 6), ∀ k ≤ t.val+1, fitsColumn (t.val+1)
    (fun r x y z a b c => A.ordinary i j.val ⟨r,x,y,z,a,b,c⟩ + A.wild i j.val r) k = true

theorem joined_le {A : TicketInputs} {t : Fin 28} {cuts : Thresholds}
    {Z : Bool → Window → ℕ} (lo : 2 ≤ t.val) (ok : A.Valid t cuts Z) :
    joined t ≤ (A.ceiling t : ℚ) / 10^9 := by
  by_cases small : t.val ≤ 18
  · have eq := ok.saved small
    subst cuts
    exact joined_of_charges t lo small A.first Z A.menus ok.first ok.terminal ok.price ok.step
      (A.bill t) (A.ceiling t) A.ordinary A.wild ok.prefixes (A.charges t) (A.checked t)
  · have large : 19 ≤ t.val := by omega
    exact joined_large_of_charges t large cuts (ok.flight large) A.first Z A.menus
      ok.first ok.terminal ok.price ok.step (A.bill t) (A.ceiling t) A.ordinary A.wild
      ok.prefixes (ok.fits large) (A.charges t) (A.checked t)

/-- The ceiling budget now depends only on the input data. No separate
per-ticket fractions, rounding receipts or load allowances are supplied. -/
theorem retained (now : Current) {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted grid K Y) (A : Fin 28 → TicketInputs)
    (ok : ∀ t : Fin 28, 2 ≤ t.val → ∃ cuts Z, (A t).Valid t cuts Z)
    (budget : (∑ t : Fin 28, if 2 ≤ t.val then (A t).ceiling t else 0) ≤ 117578906000) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge grid K Y + target + 123/1000 := by
  refine retained_of_ceilings_from_two now good
    (fun t => if 2 ≤ t.val then (A t).ceiling t else 0) ?_ budget
  intro t lo
  obtain ⟨cuts, Z, valid⟩ := ok t lo
  rw [if_pos lo]
  exact joined_le lo valid

#print axioms joined_le
#print axioms retained

open LeanBridge (binding)

/-- Read the occupation and wild counts already defined by the grid.
No second copy of the seven prefix columns is required. -/
def ofGrid (t : Fin 28) (cuts : Thresholds) (L : Window → ℕ) (p : Fin 3 → ℕ → Menu) :
    TicketInputs where
  first := L
  menus := p
  ordinary := fun i j w =>
    let z := binding grid (Event.width i) (t.val+1) (cuts i t).1 (cuts i t).2
    z.state j w.k w.x w.y w.z w.tx w.ty w.tz
  wild := fun i j =>
    (binding grid (Event.width i) (t.val+1) (cuts i t).1 (cuts i t).2).old j

theorem valid_ofGrid (t : Fin 28) (cuts : Thresholds) (L : Window → ℕ)
    (p : Fin 3 → ℕ → Menu) (Z : Bool → Window → ℕ)
    (first : FirstSource (t.val+1) L) (terminal : TerminalSource (t.val+1) Z)
    (price : ∀ i, TerminalPrice (t.val+1) (p i 0) Z)
    (step : ∀ i, ∀ m < 6, Stage (Event.width i) (7-(m+1)) (t.val+1) (p i (m+1)) (p i m))
    (saved : t.val ≤ 18 → cuts = settingsAt t)
    (flight : 19 ≤ t.val → Reuse.Check grid cuts t)
    (fits : 19 ≤ t.val → ∀ (i : Fin 3) (j : Fin 6), ∀ k ≤ t.val+1,
      let z := binding grid (Event.width i) (t.val+1) (cuts i t).1 (cuts i t).2
      fitsColumn (t.val+1) (jointSource (z.state j.val) (z.old j.val)) k = true) :
    (ofGrid t cuts L p).Valid t cuts Z := by
  refine ⟨first, terminal, price, step, ?_, saved, flight, fits⟩
  intro i j _ k _
  simp only [prefixSlice, List.all_eq_true, decide_eq_true_eq]
  intro x _ y _ z _ a _ b _ c _
  exact le_rfl

#print axioms valid_ofGrid
end TicketInputs
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
