import Uniform2754LightThreeBillsChain
import Uniform2754LightThreeRowsTotal
import Uniform2754LightThreeUnitsFive

/-! UNTESTED. The load-three total bound assembled: rows 1..5 come from stored stage-check chains
(`three_bills_of_chain` with `p = r i (6-b)`), row 6 and the root row 0 are supplied bounds `R6` and `R0`, row 7
is zero. `threeTotal_le_rows` sums them. This is the statement W2's per-width chains and root/row-six
numbers plug into. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FittedLoad

def chainRowBound (base : Fin 3 → ℕ → Menu) (r : Fin 3 → ℕ → Menu) (R0 R6 : Fin 3 → ℕ)
    (b : ℕ) (i : Fin 3) : ℕ :=
  if b = 0 then R0 i else if b = 6 then R6 i else if b = 7 then 0 else
    leastUnit
      (prefixAmount 3 (((three base).inputs 2).ordinary i (b-1)) (((three base).inputs 2).wild i (b-1))
        (ticketPrice (Event.width i) b 3 (r i (6-b))),
        2^192 * advanceUnit (Event.width i) b 3 (H 3)) (billWeight 2 i.val) (stagePair b)

theorem threeTotal_le_chain (base : Fin 3 → ℕ → Menu)
    (neutral : ∀ i, ∀ g, ∀ j < 4, base i 0 g j = S) (r : Fin 3 → ℕ → Menu) (R0 R6 : Fin 3 → ℕ)
    (zero : ∀ i, r i 0 = groupMenu Lcap)
    (same : ∀ i, ∀ m ≤ 6, ∀ g, ∀ j < 4, r i m g j = ((three base).base i) m g j)
    (steps : ∀ i, ∀ m < 6, Stage (Event.width i) (7-(m+1)) 3 (r i (m+1)) (r i m))
    (row0 : ∀ i, threeUnits base 0 i ≤ R0 i)
    (six : ∀ i, leastUnit (threeRatioSix base i) (billWeight 2 i.val) (stagePair 6) ≤ R6 i) :
    ((three base).inputs 2).total 2 ≤
      ((List.range 24).map fun j =>
        chainRowBound base r R0 R6 (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum := by
  refine threeTotal_le_rows base neutral (chainRowBound base r R0 R6) ?_ ?_
  · intro b hb i
    by_cases h0 : b = 0
    · subst h0
      unfold chainRowBound
      rw [if_pos rfl]
      exact row0 i
    · have e : threeUnits base b i = (((three base).inputs 2).bill 2 b i.val).2 := by
        unfold threeUnits
        rw [if_neg (by omega), if_neg (by omega), reducedThree_eq base neutral]
      rw [e]
      unfold chainRowBound
      rw [if_neg h0, if_neg (by omega), if_neg (by omega)]
      exact three_bills_of_chain base i (r i) (zero i) (same i) (steps i) b (by omega) (by omega)
  · intro i
    unfold chainRowBound
    rw [if_neg (by decide), if_pos rfl]
    exact six i

#print axioms threeTotal_le_chain
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
