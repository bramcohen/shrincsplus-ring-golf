import Uniform2754ChainLateProofZero
import Uniform2754ChainLateProofCensus
/-!
The Late projected rows, reduced to the census input (danieljperry-c1, CH38).

`reduced` (`Uniform2754ChainLateProofZero.lean`) splits a Late cell at dates 32..43 into the
direct part, the projected part (`needsProjection`, the 447 rows) and the incomplete part.  This
file closes the projected part: `part j k i m` is `scale k i * piece k (i+1) j m` and `piece` is
`occurrenceCost (completeClass j (span j) _ m)`, which is exactly the left side of `measured`
(`Uniform2754ChainLateProofCensus.lean`, stated for `n ≤ 28`).  So the projected rows need no new
machinery and no deck: they fall to the same named input as the endpoint line, namely a profile
mass that dominates the census on the grid.

* `spanLo`, `spanLast` are the two side conditions of `measured` at a Late date, from `j < 44`.
* `pieceBound` is one class: `piece ≤ projectedBill … (total (grid n) mass)` under that input.
* `projectedBound` is the row: `projected j k i ≤ scale k i * ∑ m ∉ ordered, projectedBill …`.
* `projectedCensus` is the same with `mass := census`, which needs no input at all.
* `cellProjected` puts it back into `reduced`, leaving the direct and incomplete parts untouched.

No `sorry`.  No data.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.LateCount (projectedBill)
open Reentry.Uniform2754.HighSource.LateCount.Full (Profile census grid total)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

namespace Projected

/-- The class span of a Late date is at least two. -/
theorem spanLo (j : Fin 44) : 2 ≤ span j.val := by
  have := j.isLt
  unfold span
  omega

/-- A Late date plus its span stays inside the horizon. -/
theorem spanLast (j : Fin 44) : j.val + span j.val ≤ 46 := by
  have := j.isLt
  unfold span
  omega

theorem scaleNN (k : Fin 3) (i : Fin 28) : 0 ≤ scale k i := by
  unfold scale Load.commonPrice Load.common
  positivity

/-- **One projected class.**  Under the LateCount.Full.census input at `n = i + 1`, the class price `OrbitLimits.Suffix.AnyCut.Forest.Physical.piece` is at
most the projected bill of that class against the profile mass. -/
theorem pieceBound (j : Fin 44) (k : Fin 3) (i : Fin 28) (m : Fin 9) (mass : Profile → ℚ)
    (upper : ∀ p ∈ LateCount.Full.grid (i.val + 1), LateCount.Full.census k (Nat.succ_pos i.val) j.isLt p ≤ mass p) :
    OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k (i.val + 1) j.val m ≤
      projectedBill (i.val + 1) j.val (span j.val) m
        (LateCount.Full.total (LateCount.Full.grid (i.val + 1)) mass k (i.val + 1) j.val) :=
  LateCount.Full.measured k (Nat.succ_pos i.val) j.isLt (by omega) (spanLo j) (span_le j.val)
    (spanLast j) m mass upper

/-- **The projected row.**  The 447 rows `needsProjection` keeps are bounded by the same input;
nothing here depends on a deck or on a sweep. -/
theorem projectedBound (j : Fin 44) (k : Fin 3) (i : Fin 28) (mass : Profile → ℚ)
    (upper : ∀ p ∈ LateCount.Full.grid (i.val + 1), LateCount.Full.census k (Nat.succ_pos i.val) j.isLt p ≤ mass p) :
    projected j k i ≤ scale k i * ∑ m : Fin 9, if ordered j m then 0 else
      projectedBill (i.val + 1) j.val (span j.val) m
        (LateCount.Full.total (LateCount.Full.grid (i.val + 1)) mass k (i.val + 1) j.val) := by
  rw [projected, mul_sum]
  refine sum_le_sum fun m _ => ?_
  by_cases o : ordered j m
  · simp [o]
  rw [if_neg o, if_neg o, part]
  exact mul_le_mul_of_nonneg_left (pieceBound j k i m mass upper) (scaleNN k i)

/-- The same row bound with the LateCount.Full.census itself as the mass, which assumes nothing. -/
theorem projectedCensus (j : Fin 44) (k : Fin 3) (i : Fin 28) :
    projected j k i ≤ scale k i * ∑ m : Fin 9, if ordered j m then 0 else
      projectedBill (i.val + 1) j.val (span j.val) m
        (LateCount.Full.total (LateCount.Full.grid (i.val + 1)) (LateCount.Full.census k (Nat.succ_pos i.val) j.isLt) k (i.val + 1) j.val) :=
  projectedBound j k i _ fun _ _ => le_rfl

/-- **The cell, with the projected part discharged.**  Only the direct and incomplete parts are
left; the projected part is now a profile-mass bill. -/
theorem cellProjected (j : Fin 44) (k : Fin 3) (i : Fin 28) (hj : 32 ≤ j.val)
    (mass : Profile → ℚ)
    (upper : ∀ p ∈ LateCount.Full.grid (i.val + 1), LateCount.Full.census k (Nat.succ_pos i.val) j.isLt p ≤ mass p) :
    cell j k i ≤ direct j k i +
      (if needsProjection j i then scale k i * ∑ m : Fin 9, if ordered j m then 0 else
        projectedBill (i.val + 1) j.val (span j.val) m
          (LateCount.Full.total (LateCount.Full.grid (i.val + 1)) mass k (i.val + 1) j.val) else 0) +
      (if j.val < 34 then incomplete j k i else 0) := by
  have step : (if needsProjection j i then projected j k i else 0) ≤
      (if needsProjection j i then scale k i * ∑ m : Fin 9, if ordered j m then 0 else
        projectedBill (i.val + 1) j.val (span j.val) m
          (LateCount.Full.total (LateCount.Full.grid (i.val + 1)) mass k (i.val + 1) j.val) else 0) := by
    by_cases h : needsProjection j i
    · rw [if_pos h, if_pos h]
      exact projectedBound j k i mass upper
    · rw [if_neg h, if_neg h]
  rw [reduced j k i hj]
  linarith [step]

#print axioms projectedBound
#print axioms cellProjected

end Projected
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
