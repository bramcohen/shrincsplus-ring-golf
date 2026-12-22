import Uniform2754LightThreeChainTotal
import Uniform2754LightThreeBillZero

/-! UNTESTED. `threeTotal_le_chain` with its two open premises discharged: the root row bound is
`three_bill_zero` (24 root cap checks per width against the stored chain entry five), and row six is bounded by
its own least unit. What remains for a numeric total bound is only data: a stored chain `r i` per width with
its stage checks, and the root hits. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FittedLoad

theorem threeTotal_le_closed (base : Fin 3 → ℕ → Menu)
    (neutral : ∀ i, ∀ g, ∀ j < 4, base i 0 g j = S) (r : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (zero : ∀ i, r i 0 = groupMenu Lcap)
    (same : ∀ i, ∀ m ≤ 6, ∀ g, ∀ j < 4, r i m g j = ((three base).base i) m g j)
    (steps : ∀ i, ∀ m < 6, Stage (Event.width i) (7-(m+1)) 3 (r i (m+1)) (r i m))
    (checked : ∀ i, FitMenu.checkRootCaps (Event.width i) 3 (((three base).base i) 6) (r i 5) (hits i) = true) :
    ((three base).inputs 2).total 2 ≤
      ((List.range 24).map fun j =>
        chainRowBound base r
          (fun i => leastUnit
            (ticketRoot (Event.width i) 3 (rootMenu (((three base).base i) 6) (hits i)),
              (Event.width i)^3 * advanceUnit (Event.width i) 0 3 (H 3)) (billWeight 2 i.val) (stagePair 0))
          (fun i => leastUnit (threeRatioSix base i) (billWeight 2 i.val) (stagePair 6))
          (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum := by
  refine threeTotal_le_chain base neutral r _ _ zero same steps ?_ fun i => le_rfl
  intro i
  have e : threeUnits base 0 i = (((three base).inputs 2).bill 2 0 i.val).2 := by
    unfold threeUnits
    rw [if_neg (by decide), if_neg (by decide), reducedThree_eq base neutral]
  rw [e]
  exact three_bill_zero base i (r i) (hits i) (zero i) (same i) (steps i) (checked i)

#print axioms threeTotal_le_closed
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
