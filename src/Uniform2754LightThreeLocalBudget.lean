import Uniform2754LightLocalBudget
import Uniform2754LightThreeClosedTotal
import Uniform2754LightThreeUpperTotal

/-! UNTESTED. Load three closes its own invoice: `FittedLoad.three_valid` gives the `Unpacked` premise, and
either total bound (`threeTotal_le_closed` or `threeTotal_le_upper`) with a numeric cap gives
`BankLoad.LocalBudget 2 cap`, the first premise of `BudgetBlock.terminal`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace FittedLoad

theorem three_unpacked (base : Fin 3 → ℕ → Menu) : (three base).Unpacked 2 :=
  let v := three_valid base
  ⟨v.first, v.terminal, v.bases, v.saved, v.flight⟩

theorem three_localBudget (base : Fin 3 → ℕ → Menu) (cap : ℕ)
    (total : ((three base).inputs 2).total 2 ≤ cap * 10^6) : BankLoad.LocalBudget 2 cap :=
  BankLoad.localBudget_of_total (by decide) (three_unpacked base) total

theorem three_localBudget_of_closed (base : Fin 3 → ℕ → Menu)
    (neutral : ∀ i, ∀ g, ∀ j < 4, base i 0 g j = S) (r : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (zero : ∀ i, r i 0 = groupMenu Lcap)
    (same : ∀ i, ∀ m ≤ 6, ∀ g, ∀ j < 4, r i m g j = ((three base).base i) m g j)
    (steps : ∀ i, ∀ m < 6, Stage (Event.width i) (7-(m+1)) 3 (r i (m+1)) (r i m))
    (checked : ∀ i, FitMenu.checkRootCaps (Event.width i) 3 (((three base).base i) 6) (r i 5) (hits i) = true)
    (cap : ℕ)
    (small : ((List.range 24).map fun j =>
        chainRowBound base r
          (fun i => leastUnit
            (ticketRoot (Event.width i) 3 (rootMenu (((three base).base i) 6) (hits i)),
              (Event.width i)^3 * advanceUnit (Event.width i) 0 3 (H 3)) (billWeight 2 i.val) (stagePair 0))
          (fun i => leastUnit (threeRatioSix base i) (billWeight 2 i.val) (stagePair 6))
          (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum ≤ cap * 10^6) :
    BankLoad.LocalBudget 2 cap :=
  three_localBudget base cap
    ((threeTotal_le_closed base neutral r hits zero same steps checked).trans small)

#print axioms three_unpacked
#print axioms three_localBudget
#print axioms three_localBudget_of_closed
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
