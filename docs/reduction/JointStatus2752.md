# hM1 joint status after baf2e97f1

**Decision.** The final budget looks adequate. The physical history estimate
is still open and direct enumeration is infeasible. No unconditional joint
proof yet. New modules are queued, with kernel and axiom checks pending.

## What remains for jointOfLedgers

Supply one concrete ledger per selected case (9,704 across 75 pairs).
LedgerTests needs proofs only on live cases. Three families remain.

1. **Conditional history inequality.** For each supported trace u, pick a
   first menu and use the same nonnegative edge prices w as in the rows.
   For every prescribed initial center set I and viable offset representative
   o of length h, with n final centers and final flag f, prove

       pinnedTotal S c u I o ≤ orderedCount n o.2 · (g f / 2048)^h · ∏ᵢ rowPriceᵢ.

   By pinnedTests_iff and quoteFloor this covers the product and zero
   allowance tests. The left side sums over accepted terminal columns and
   injective rosters the conditional mean given I. Each nonzero summand
   uses firstBill times 44 slotBills on original tickets with the recipe
   from the substituted tickets (forcedPlain). The recipe, event and guard
   tests still matter. No measured upper ratio yet. Budget for extra loss
   here should be assumed **zero** until the history argument is priced.

2. **Row and entry inequalities.** Instantiate rates, first tables, operators,
   live transitions and a nonempty set of required pairs per entry.
   Dispatch bounds each edge by scale times its row (the first block uses
   a sieve mixture and divides w by 257/256). RowCost bounds both side
   sums by the entry envelope. RawPaid tests maximum left, maximum right
   and their sum against the three raw allowances, including zero outside
   the grid. No positive local slack is established. The plan has 650,168
   block/flag positions and 268,113 free variants, hence 918,281–1,186,394
   operator occurrences including optional forced variants, before sharing.

3. **75 integer tests** 257 ΣY ≤ 256 ΣxOf per pair, including cases
   with zero book entries (9 such entries). The exact old nonspill book
   weighs 2,526,823,402.17 ticks. Assuming the [cs75 estimates](InteriorJointClosure2752.md),
   74 pairs clear even using whole-tick ceilings. For k=2,q=4 the ceiling
   loses 0.77949 tick. Replaying all 153 load-four affine bands gives that
   pair 1.228319902 − (257/256)·1.148529157 = **+0.075304303 tick**.
   The worst replayed positive band is the triple at k=2,q=4,j=27,e=4,
   ratio 0.941739442 before scaling, 5.4582% room after scaling. This
   agrees with the published 941740 ppm upper estimate. Transfer from
   affine to the concrete ledger remains to prove. The separate 256-shard
   handoff reserve is only 257/256 − (1+255/65535) = 1/65792.

## Size and next estimate

[Reproducer](scripts/JointStatus2752.py) gives upper counts of 28,240,119
entering rows and 6.301·10³¹ conditional comparisons before reachability.
The latter allows 2^q subsets, counts capped at 18 then 12, nine side
bits, up to nine mark bits, one carried change and up to 47 patterns
per the independent minimality count. These are structural ceilings,
not live counts. **Estimate the history-to-row comparison first** on
the tight triple above and a nontriple with a carried change. Check the
largest crossed side sums against each raw allowance, especially zero
entries and the folded tail. A shared symbolic induction over runs and
labels is needed even if both pilots fit. Additional exact changes of
variables alone will not yield a tractable numerical check.
