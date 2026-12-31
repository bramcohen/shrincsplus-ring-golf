# Joint retain port at 2,752

**Statement.** At `7b845903b7`, assume the 26 joint load comparisons
`JointRows` at unit 2^500 and the 23 natural terminal comparisons
`WalkRows` below. Then the sum of retainedAt is at most
1023.28 + 0.123 µG. This specializes
[RetainJoint](RetainJoint2752.md) directly through
[Bulk.retain_natural](../../src/Uniform2752LocalFourM1.lean).
The following proposed terms have not been built. The table checks
establish the budgets of the right sides only. The two families of
comparisons are mathematical inputs.

## 1. Imports, tables and exact comparisons

In both tables t.val = q−1. The first two entries are zero.
The 26 nonzero numerators are exact dyadics scaled by 2^71,
in load order from the first hexadecimal column of the upper
replay. The terminal list uses billionths.

```lean
import Uniform2752LocalFourM1
import Uniform2754ChainRadiusProofJointShiftLightPriceThree
import Uniform2754ChainRadiusProofJointShiftLightFourOnce
import Uniform2754ChainRadiusProofJointShiftLightFiveTotal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
open Finset Contacts Cover Batch Paths
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Radius.Reuse.Later (joined joinedBound)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

def numerators : List ℕ :=
  [0, 0,
   0x14c3d729565439, 0x33f6d926bf843c0, 0x2ecf8aa8fa9b7e00,
   0x17d7d4415cf03b000, 0x834772fa455558000, 0x21a12fe13807d20000,
   0x6d39479e003e680000, 0x1209cfc322a00400000, 0x28dff8bcb886ec00000,
   0x51f6ffe6654bb400000, 0x90188a01949c9800000, 0xeb48dba752040800000,
   0x14d5b05d6025db000000, 0x1a7b20bb2b8225000000, 0x1f0df65df98962000000,
   0x23de871709d00c000000, 0x264c6a02194cbc000000, 0x2860ba76338932000000,
   0x2860d9217c0bdc000000, 0x2793a8d3808d8c000000, 0x220521efd0f480000000,
   0x1e9f9a9ffdfb20000000, 0x1c07d42689fcab000000, 0x154b7153a1c8f5000000,
   0x16759ff855fd80000000, 0x10adf32cae3f1e000000]

def terminalTicks : List ℕ :=
  [0, 0, 350957700, 54626071, 976935797, 191612, 1393237, 7129420,
   27877496, 86392893, 225875004, 521530478, 1032007513, 1864617807,
   2907203637, 4068559773, 5228989922, 6517411898, 7611887212,
   8629855672, 9530356271, 9738968073, 8969138870, 8757156968,
   8374780860, 6504183839, 7475621356, 5632757047]

def zCap (t : Fin 28) : ℚ := (numerators.getD t.val 0 : ℚ) / 2^71
def tCap (t : Fin 28) : ℚ := (terminalTicks.getD t.val 0 : ℚ) / 10^9

theorem zSum : (∑ t, zCap t) = 2167998244393443554838009 / 2^71 := by
  decide +kernel

theorem tSum : (∑ t, tCap t) = 105096406426 / 10^9 := by
  decide +kernel

def jointTable : Cohorts.Offset.Tables :=
  fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d

def zRow (t : Fin 28) : ℚ :=
  (∑ k : Fin 3, Load.commonPrice k t *
    accountRate (lanes shelf (2^500)) (finalLane HistU16B8N1.catalogue (2^500))
      jointTable k t) * 10^6

def JointRows : Prop := ∀ t : Fin 28, 3 ≤ t.val+1 → zRow t ≤ zCap t
def WalkRows : Prop := ∀ t : Fin 28, 6 ≤ t.val+1 → joined t ≤ tCap t
```

## 2. Summation and physical link

Continue in the same namespace. The direct identity uses the
same order of sums as [measuredBound](../../src/Uniform2754ChainRadiusProofJointShiftJoined.lean).
Only the joint column enters. All three small terminal suppliers
already bound measured.

```lean
theorem directOfRows (rows : JointRows) :
    directPrice (2^500) jointTable ≤ 918182972 / 10^6 := by
  have eq : directPrice (2^500) jointTable = ∑ t, zRow t := by
    unfold directPrice tableCost zRow
    rw [← sum_mul, sum_comm]
  rw [eq]
  refine le_trans (b := ∑ t, zCap t) (sum_le_sum ?_) ?_
  · intro t _
    by_cases h : t.val+1 ≤ 2
    · simp only [zRow, accountRate, if_pos h, mul_zero, sum_const_zero, zero_mul]
      unfold zCap
      positivity
    exact rows t (by omega)
  · rw [zSum]
    norm_num

theorem terminalOfRows (rows : WalkRows) :
    dutyPrice (Radius.naturalDeck gridUnit) ≤ 105096406426 / 10^9 := by
  refine Radius.measuredBound.trans ?_
  rw [← tSum]
  apply sum_le_sum
  intro t _
  by_cases h : t.val+1 ≤ 2
  · simp only [Radius.measured, Radius.forwardRate, if_pos h, mul_zero,
      sum_const_zero, zero_mul]
    unfold tCap
    positivity
  by_cases hi : 6 ≤ t.val+1
  · exact (joinedBound t).trans (rows t hi)
  have small : t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases small with rfl | rfl | rfl
  · exact Radius.Reuse.Later.paidThree.trans (by decide +kernel)
  · exact Radius.Reuse.Later.paidFourOnce.trans (by decide +kernel)
  · exact Radius.Reuse.Later.FiveCandidate.paidFive.trans (by decide +kernel)

theorem retainOfRows (z : JointRows) (w : WalkRows) :
    (∑ i : Fin 26, retainedAt i) ≤ 102328/100 + 123/1000 := by
  have hu : 0 < (2 : ℕ)^500 := by positivity
  exact (retain_natural hu (directOfRows z) (terminalOfRows w)).trans (by norm_num)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
```

## 3. Supplying the inputs

Run the [checker](scripts/RetainJointPort2752.py) at the root with
the upper file from [RetainDelta](RetainDelta2752.md).

```sh
python3 -I -B docs/reduction/scripts/RetainJointPort2752.py --upper "$B/hi"
python3 -I -B docs/reduction/scripts/RetainJointPort2752.py --emit
```

The second command prints the two blocks in order with finite
dispatch terms inserted. It can run without the replay file.
In the first command a positive endpoint 0x1.fpE with m hexadecimal
fraction digits represents the integer formed by concatenating
1 and f, shifted by 71 + E − 4m bits, over 2^71. The minimum shift
here is zero. Removing trailing zero digits does not change the
integer. The check uses no floating point arithmetic. It compares
each scaled numerator and also recovers the per-load billionth
ceilings in RetainJoint by integer ceiling division.

* `assembleJointRows` accepts `zRow (q−1) ≤ zCap (q−1)` at each
  concrete q = 3,…,28. A checked rational evaluator giving a/b
  with b > 0 may close the remaining comparison by
  a · 2^71 ≤ b · numerators[q−1]. The numerical enclosure in
  RetainDelta is evidence for these hypotheses. Rounding each
  endpoint up to billionths first weakens it. To use those weaker
  goals replace the direct table and zSum together.
* `assembleWalkRows` accepts `joined (q−1) ≤ tCap (q−1)` for
  q = 6,…,28. For example use `(walk6 r0 r1 r2).trans (by decide +kernel)`
  in the expected type. From 20 onward use
  `(walk20 r0 r1 r2 (checks20 streams)).trans (by decide +kernel)`
  with the corresponding index. These terms refer to the proposal
  in [WalkPort](WalkPort2752.md). The final numerical step touches
  only the literal cap and the list lookup. Those later loads
  use joined = measured and need both Check and ready.
* For the axioms probe include zSum, tSum, both dispatchers,
  directOfRows, terminalOfRows and retainOfRows. Proving these
  conditional declarations leaves the actual row suppliers open.
