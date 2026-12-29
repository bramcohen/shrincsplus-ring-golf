# Four retained layers via `lowBill exactValid` → `ClosedHigh.Screened`

> **Walk update.** Both terminal choices in the price table below use
> superseded Walk rows. Recheck the combined price before using either
> budget.
> See [Refined Walk bills](Uniform2754WorkerThreeWalkBill2752.md).

**Paper implication.** Keep the rates on `57fda330`. Given the direct
witnesses and terminal inequalities below, the four physical layers
cost at most **1,062.751088447 µG including the 0.123 fee**. With the
other five physical bounds of the receipt, this gives
`Ledger2752.ClosedHigh.Screened S Uniform2754.PairedLow.RaisedChecks
(receiptTotal F Y C G E) D` for every sheet S. The proof never needs
`Current` on that revision. It leaves the old `ReceiptCut.table` open.

## 1. The common quantity

Write R for [the retained sum](https://github.com/bramcohen/shrincsplus-ring-golf/blob/57fda330fb0119e10091108803336117346a144e/src/Uniform2754FinalLoads21.lean#L9-L16).
With k ranging over the three widths and d over 0 through 3, it is

```text
R = 10⁶ ∑ (i : Fin 26) ∑ k, Load.commonPrice k i.succ.succ
                       · ∑ d, occurrenceCost (deepAt (28+d.val)) k (i.val+3).
```

[The event and average](https://github.com/bramcohen/shrincsplus-ring-golf/blob/57fda330fb0119e10091108803336117346a144e/src/Alias29ContactsPartition.lean#L15-L19)
specify every summand. On a bucket a and ticket r the event requires
`Event.regular k a r` and `First` at the indicated layer on their tapes,
path and digits. Average its indicator over r, multiply by
`Load.unitCap k` and average over a. Neither the event nor the
[weight](https://github.com/bramcohen/shrincsplus-ring-golf/blob/57fda330fb0119e10091108803336117346a144e/src/Alias29Normalize.lean#L24) uses a history price.
The first two loads of [actualFour](https://github.com/bramcohen/shrincsplus-ring-golf/blob/57fda330fb0119e10091108803336117346a144e/src/Uniform2754FinalOccurrence21.lean#L7-L9)
are zero. Thus `retained_exact` gives `tableCost actualFour = R / 10⁶`.

The same expansion defines R in `1ecf9bd5`. For each i, k, d the two
finite sums have identical types, weights, predicates and ranges.
Pointwise equality followed by summation transports a bound on R.
The [history argument](Uniform2754WorkerThreeWarm.md#physical-proof)
justifies the auxiliary estimate with `Warm.basic` and `Warm.basicLaw`.
Only that calculation uses the [repaired no-ticket price](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ecf9bd5f05e00d09c48de9f48f07e205d7d12d0/src/Uniform2754OrdinaryHistoryDrawPrecise.lean#L16-L37).
The estimate on [the target revision](https://github.com/bramcohen/shrincsplus-ring-golf/blob/57fda330fb0119e10091108803336117346a144e/src/Uniform2754OrdinaryHistoryDrawPrecise.lean#L16-L37)
can keep its own no-ticket rule.

## 2. Bound R before changing revisions

Work throughout this section in `1ecf9bd5`. In
`Adjusted.Tight.Bulk`, [afterNine](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ecf9bd5f05e00d09c48de9f48f07e205d7d12d0/src/Uniform2754ChainWarmProofAfterNine.lean#L10-L14)
has type [Funded](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ecf9bd5f05e00d09c48de9f48f07e205d7d12d0/src/Uniform2754ChainWarmProofCarry.lean#L27-L31)
at load 9 and price 936815578798/10⁹. This price includes the grouped
allowances at loads 10–28. Replace those allowances exactly once.

Use [Temperature.selected](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ecf9bd5f05e00d09c48de9f48f07e205d7d12d0/src/Uniform2754ChainRimWarmSelected.lean#L1-L4)
for `now` and [naturalChecked](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ecf9bd5f05e00d09c48de9f48f07e205d7d12d0/src/Uniform2754ChainRadiusProofJointShiftDeck.lean#L42-L53)
at the positive `gridUnit` for `due`. Write 𝒟 for this natural deck.
With i indexing load i.val+1, take

```text
delta i = 0                                      if i.val < 9
          WarmTail.proposal i − groupedCaps i    otherwise.
```

The first branch gives the zero premise of `Funded`. In the second,
`groupedCaps i + delta i = WarmTail.proposal i`, so
[allRemaining](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ecf9bd5f05e00d09c48de9f48f07e205d7d12d0/src/Uniform2754ChainWarmProofCompleteWarm.lean#L50-L80)
at `9 ≤ i.val` gives the required witness. Apply
`afterNine Temperature.selected due delta zero ok`. Sum the **signed**
differences, as in [WarmTail.retained](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ecf9bd5f05e00d09c48de9f48f07e205d7d12d0/src/Uniform2754ChainWarmProofWarmTail.lean#L49-L86),
keeping the exact `budget` identity before rounding. In billionths of a µG,

```text
∑ delta = 952579650540 − 930481044555 = 22098605985
direct  = 936815578798 + 22098605985  = 958914184783.
```

Hence R ≤ 958.914184783 + dutyPrice 𝒟 + 0.123. The existing
`warmRetained` also works if 958.920 suffices.

[measuredBound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ecf9bd5f05e00d09c48de9f48f07e205d7d12d0/src/Uniform2754ChainRadiusProofJointShiftJoined.lean#L42-L51)
and summing [joinedBound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ecf9bd5f05e00d09c48de9f48f07e205d7d12d0/src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean#L67-L117)
give dutyPrice 𝒟 ≤ ∑ measured ≤ ∑ joined. Loads 1 and 2 vanish.
For loads 6–28 use the [stage inequalities](Uniform2754WorkerThreeLastWalk.md)
totalling 103.713886858. For loads 3–5 choose one row of this table.
The [Walk](Uniform2754WorkerThreeWalk.md) values are 20, 630 and 16156
billionths. The [paid bounds](Uniform2754WorkerThreeFourReceipt.md#terminal-part-and-conclusion)
are 350957700, 54626071 and 976935797 billionths.

| Loads 3–5 | Terminal total | F = direct + terminal | Bound on R | Room below 1069.202906 for F |
|---|---:|---:|---:|---:|
| Walk | 103.713903664 | 1062.628088447 | 1062.751088447 | 6.574817553 |
| Paid | 105.096406426 | 1064.010591209 | 1064.133591209 | 5.192314791 |

The output of this step is just `∑ i, retainedAt i ≤ F + 123/1000`.
It has no deck, guide or history-price parameter.

## 3. Use the physical inequality on `57fda330`

Use §1 to take the last inequality as `retain`. Assume the
[remaining five bounds](https://github.com/bramcohen/shrincsplus-ring-golf/blob/57fda330fb0119e10091108803336117346a144e/src/Uniform2752Receipt.lean#L112-L126)
on `totalCost tripleRows`, `totalCost otherRows`, `totalCost gapRows`,
`Edge.late * 10^6` and `10^6 * largeBill (during deepRate)`, with
right sides Y, C, G, E and D respectively.

1. By [splitTotal](https://github.com/bramcohen/shrincsplus-ring-golf/blob/57fda330fb0119e10091108803336117346a144e/src/Uniform2754ChainPhysicalInvoiceSplit.lean#L33-L38)
   the first three imply `∑ i, cost exactRows i ≤ Y + C + G`.
   Equivalently take Y, C and G to be the actual costs and use any
   proved bound on their sum for the final numerical substitution.
2. Apply [lowBill](https://github.com/bramcohen/shrincsplus-ring-golf/blob/57fda330fb0119e10091108803336117346a144e/src/Uniform2754ChainPhysicalInvoiceBudget.lean#L11-L20)
   with [exactValid](https://github.com/bramcohen/shrincsplus-ring-golf/blob/57fda330fb0119e10091108803336117346a144e/src/Uniform2754ChainPhysicalInvoiceSplit.lean#L9-L15),
   budget Y+C+G, late allowance E, retained allowance F+123/1000 and
   lo = [receiptTotal F Y C G E](https://github.com/bramcohen/shrincsplus-ring-golf/blob/57fda330fb0119e10091108803336117346a144e/src/Uniform2752M1.lean#L59-L62).
   The balance is equality by associativity. This gives
   `hsmall : smallBill deepRate ≤ lo / 10^6`. The addend 9.199
   enters at this step. The 0.123 is already in the retained allowance.
3. Divide the fifth inequality by 10⁶ to give
   `hlarge : largeBill (during deepRate) ≤ D / 10^6`. Construct
   [Screened](https://github.com/bramcohen/shrincsplus-ring-golf/blob/57fda330fb0119e10091108803336117346a144e/src/Uniform2752ScreenedCore.lean#L15-L24)
   by `⟨Uniform2754.PairedLow.verified, hsmall, hlarge⟩`.

For S.scale = 5713/4002 apply `screenedPricesAt` to this proof,
`paired_candidate S hS` and the separate high `both` bound as in
[m1_prices](https://github.com/bramcohen/shrincsplus-ring-golf/blob/57fda330fb0119e10091108803336117346a144e/src/Uniform2752M1.lean#L81-L103). With the
[interior and late bounds](Uniform2754WorkerThreeReceiptSum.md#1-one-receipt)
2132570680/2²⁰ and 1139739434/2²⁰, the respective upper bounds on
(5713/4379) · 2786.815191 + (5713/4002) · lo, rounded **up** to
10⁻⁹ µG, are 9620.964522153 and 9622.938094936. This arithmetic
does not supply D or the high `both` bound.

## 4. Replay and scope

From a checkout containing both Git revisions, run

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreePhysicalFour.py
```

The [check](scripts/Uniform2754WorkerThreePhysicalFour.py) compares
the toolchain and dependency pins and walks the local imports of
`Alias29ContactsPartition`, `Alias29ContactsBill`, `Alias29Balance`,
`Alias29Normalize` and `Alias29HeavySum`. All 1,238 local sources match
by Git blob. It separately compares the files defining `actualFour`,
`retainedAt` and the named invoice and terminal steps. It reads the
26 witness prices and 78 width subtotals and checks the sums. To
check all 624 stage prices, append the two transcript paths from the
[full replay](Uniform2754WorkerThreeFourReceipt.md).

These are source and arithmetic checks. The direct witnesses still
need their generated dependencies and the terminal rows need proofs.
For a Lean port, prove §2 with the auxiliary estimates over one shared
set of physical definitions. Import its conclusion into §3. Matching
source files by itself gives no Lean proof across separately compiled
environments.
