# The twelve low-load statements for the 2752 late bound

**Port specification at `36eb1bf856`.** This is the late input of
[EndToEnd2752 §3](EndToEnd2752.md). All twelve suppliers below already
have the required left side at bits = 16. The missing steps are finite
dispatch, transport from Six.ticks to directTicks and composition.
The Lean below specifies the intended terms. It has not been built.

## 1. Imports and statements

Use these imports for a single module. To separate builds, the first
thirteen suffice for the twelve cases and `lo2752`. The last four,
together with the low-load module, give the final theorem.

```lean
import LateDirectSixBound
import Uniform2754ChainPrefixProofTrace3U16Total
import Uniform2754ChainPrefixProofTrace3U32Total
import Uniform2754ChainPrefixProofTrace3U64Total
import Uniform2754ChainPrefixProofRollFour
import Uniform2754ChainPrefixProofSimple4U32Total
import Uniform2754ChainPrefixProofSimple4U64Total
import Uniform2754ChainPrefixProofMiddle5U16Total
import Uniform2754ChainPrefixProofLeanOnly5U32QuickTotal
import Uniform2754ChainPrefixProofLeanOnly5U64QuickTotal
import Uniform2754ChainPrefixProofLeanOnly6U16QuickTotal
import Uniform2754ChainPrefixProofLeanOnly6U32QuickTotal
import Uniform2754ChainPrefixProofLeanOnly6U64QuickTotal
import LateDirectChecked
import Uniform2754ChainLateProofDpWeightedClose
import Uniform2754ChainLateProofDpIncompleteClosed
import Uniform2752LocalFourHM1Caps

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset
namespace Late.Rows.Six
open PooledRows Ordered.Census
```

In this namespace `ticks` means [Six.ticks](../../src/LateDirectSixFees.lean),
and `directTicks` lives one level above in Late.Rows.
Use [earlyPrice](../../src/Uniform2753Early.lean) and
[sixCells](../../src/Uniform2753ThroughSix.lean) only as source for
the cases. Neither older module nor Uniform2753Tail is required by
the dispatch. The total lemmas are already parametric in bits.
Here p ranges over Fin 44. [charge](../../src/Uniform2754ChainPrefixProofAggregate.lean)
vanishes below date 32. Keep the sum over all p exactly as written.

```lean
theorem lowTicks2752 (k : Fin 3) (i : Fin 28)
    (lo : 3 ≤ i.val + 1) (hi : i.val + 1 ≤ 6) :
    (∑ p, PooledRows.charge k i p) ≤ (ticks k i : ℚ) := by
  have loads : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  have widths : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases loads with rfl | rfl | rfl | rfl <;>
    rcases widths with rfl | rfl | rfl
  · rw [show ticks 0 2 = 78 by decide +kernel, Nat.cast_ofNat]
    exact totalTrace3U16 16
  · rw [show ticks 1 2 = 6 by decide +kernel, Nat.cast_ofNat]
    exact totalTrace3U32 16
  · rw [show ticks 2 2 = 1 by decide +kernel, Nat.cast_one]
    exact totalTrace3U64 16
  · rw [show ticks 0 3 = 745299 by decide +kernel, Nat.cast_ofNat]
    exact totalRoll4U16 16
  · rw [show ticks 1 3 = 39544 by decide +kernel, Nat.cast_ofNat]
    exact totalSimple4U32 16
  · rw [show ticks 2 3 = 320 by decide +kernel, Nat.cast_ofNat]
    exact totalSimple4U64 16
  · rw [show ticks 0 4 = 3870819 by decide +kernel, Nat.cast_ofNat]
    exact totalMiddle5U16 16
  · rw [show ticks 1 4 = 596996 by decide +kernel, Nat.cast_ofNat]
    exact totalLeanOnly5U32 16
  · rw [show ticks 2 4 = 8515 by decide +kernel, Nat.cast_ofNat]
    exact totalLeanOnly5U64 16
  · rw [show ticks 0 5 = 8189112 by decide +kernel, Nat.cast_ofNat]
    exact totalRollSix 16
  · rw [show ticks 1 5 = 2774833 by decide +kernel, Nat.cast_ofNat]
    exact totalLeanOnly6U32 16
  · rw [show ticks 2 5 = 109062 by decide +kernel, Nat.cast_ofNat]
    exact totalLeanOnly6U64 16

theorem lo2752 (k : Fin 3) (i : Fin 28)
    (lo : 3 ≤ i.val + 1) (hi : i.val + 1 ≤ 6) :
    (∑ p, PooledRows.charge k i p) ≤ (directTicks k i : ℚ) := by
  rw [early k i hi]
  exact lowTicks2752 k i lo hi

end Late.Rows.Six
```

The first three total lemmas are in Late.PooledRows and the remaining
nine in Late.Ordered.Census. The order is load first, then width.
Load is i.val + 1. The cap 1 in the third case uses Nat.cast_one.
[Six.early](../../src/LateDirectSixBound.lean) points from directTicks
to ticks, so the rewrite in lo2752 is forward.

## 2. Final composition

Continue inside Physical. For a second file reopen that namespace
after the imports.

```lean
theorem lateDirect2752 : Late.Rows.pooled Late.direct ≤ 723609753 :=
  Late.Rows.Six.weighted Late.Rows.Six.lo2752

theorem lateBatched2752 : Edge.late * 10^6 ≤ batchedTargets.late :=
  Late.Rows.weightedLate lateDirect2752 Late.Rows.weightedIncompleteClosed

theorem lateSum2752 : lateSum ≤ 1144 := by
  have cap : batchedTargets.late ≤ 1144 := by
    change (1199570944 : ℚ) / 2^20 ≤ 1144
    exact batched_late_le_cap
  exact lateBatched2752.trans cap

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
```

[Six.weighted](../../src/LateDirectChecked.lean) uses the whole-cell
allowance through load six by direct_le_charge and the verified direct
inequalities from load seven. It weakens the checked total 723140559
to 723609753. [weightedLate](../../src/Uniform2754ChainLateProofDpWeightedClose.lean)
already supplies weightedProjection. With
[weightedIncompleteClosed](../../src/Uniform2754ChainLateProofDpIncompleteClosed.lean)
the sum in [pooled_split](../../src/Uniform2754ChainLateProofDpPooled.lean)
is at most 723609753 + 89609654 + 384789314 = 1198008721 ticks,
leaving 1562223 under [batchedLateTicks](../../src/Uniform2754ChainPhysicalInvoiceBatched.lean).
Divide by 2^20 once. [batched_late_le_cap](../../src/Uniform2752LocalFourHM1Caps.lean)
then gives the Fold input with L = 1144, hL = le_rfl. The same theorem
fits the bands allocation. No individual date bound follows by reversing
the pooled sum.

## 3. Checks for the port

Check the five theorem names above with their enclosing namespaces.
A proof of lo2752 alone still requires the pooled composition.
The generated direct fees, shared rows and late product tables are
transitive dependencies. A check of this text or of the twelve
integer literals does not establish import availability or certify
the assembled theorem.
