import Uniform2754LateRowParts
import Uniform2754LateProjectedReduce
import Uniform2754ChainLateProofSwitch
/-!
The Late bill from the three-part interface (danieljperry-c1, CH38 item (a)).

`Uniform2754LateRowParts.lean` states the contract: a `Budget` of three tick tables, the three
named part bounds `DirectFits`, `ProjFits`, `IncFits`, and the decidable allocation check
`Allocates`.  This file closes the two ends that need the ticks closure.

* `switchRow`: under the contract against `Switch.ticks`, every Late cell fits its row, which is
  exactly the hypothesis of `Switch.bill` / `Switch.fit` (and of `settle`'s row form).
* `switchFit`: the Late edge meets `mixedTargets` from the contract alone.
* `projFits_of_census`: the census side discharges `ProjFits` from the projected reduction
  (`Projected.projectedBound`) on the `needsProjection` rows and from `projectedZero` on the
  rest.  What it leaves is one numeric inequality per projected row (the bill at the chosen
  mass is at most the budget) and the census input itself.

`DirectFits` is what deck receipts provide (`Receipt.valid` gives `direct ≤ price`), and
`IncFits` is the incomplete block's named input; both are left to their owners.

No `sorry`.  No data.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.LateCount (projectedBill)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

namespace Rows

variable (B : Budget)

/-- **The Late row bound from the contract**, in the form `Switch.fit` consumes. -/
theorem switchRow (hA : Allocates B Switch.ticks)
    (hD : DirectFits B) (hP : ProjFits B) (hI : IncFits B) :
    ∀ j : Fin 44, 32 ≤ j.val → ∀ k (i : Fin 28), 3 ≤ i.val + 1 →
      cell j k i ≤ Switch.ticks j k i := by
  intro j h k i hi
  rw [splitCell]
  exact rowOfParts B Switch.ticks hA hD hP hI j k i ⟨h, hi⟩

/-- **The Late edge from the contract.** -/
theorem switchFit (hA : Allocates B Switch.ticks)
    (hD : DirectFits B) (hP : ProjFits B) (hI : IncFits B) :
    Edge.late * 10^6 ≤ mixedTargets.late :=
  Switch.fit (switchRow B hA hD hP hI)

/-- **The census side of the contract.**  `M j k i` is the profile mass chosen for the row; the
two hypotheses are the census input on the grid and the numeric bill check, both only on the
rows `needsProjection` keeps.  Every other Late row has `projected = 0`. -/
theorem projFits_of_census
    (M : Fin 44 → Fin 3 → Fin 28 → LateCount.Full.Profile → ℚ)
    (upper : ∀ j k i, Row j i → needsProjection j i →
      ∀ p ∈ LateCount.Full.grid (i.val + 1),
        LateCount.Full.census k (Nat.succ_pos i.val) j.isLt p ≤ M j k i p)
    (bill : ∀ j k i, Row j i → needsProjection j i →
      Late.scale k i * ∑ m : Fin 9, (if Late.ordered j m then 0 else
        projectedBill (i.val + 1) j.val (span j.val) m
          (LateCount.Full.total (LateCount.Full.grid (i.val + 1)) (M j k i) k (i.val + 1) j.val))
        ≤ B.proj j k i) :
    ProjFits B := by
  intro j k i r
  by_cases np : needsProjection j i
  · exact (Projected.projectedBound j k i (M j k i) (upper j k i r np)).trans (bill j k i r np)
  · rw [projectedZero j k i r.1 np]
    exact_mod_cast Nat.zero_le _

#print axioms switchFit
#print axioms projFits_of_census

end Rows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
