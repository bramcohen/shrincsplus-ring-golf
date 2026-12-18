# Physical interior invoice

The direct calculation prices a union of physical histories. [Lag.Valid](../src/Uniform2754ChainRimPostLagLoad.lean) on the previous route asks for the larger sum over ordered injections. A price for the union does not by itself prove this premise. Use the physical invoice below to bypass that premise. This also removes the older 14.910060861859272 μG pinned-history sensitivity from required spending. It can be retained as discretionary reserve.

## Exact substitution

Use the existing [physicalThree, actualSplit](../src/Uniform2754OutsideTripleResidual.lean). In the notation of LagLoad set X j k i equal to physicalThree j k i plus occurrenceCost (rest j.val) k (i.val+1) on inRange j with q=i.val+1≥4 and zero elsewhere. By deepSplit on that interior this is exactly occurrenceCost (deepAt j.val) k q. Use the original served and cost on this X.

Then tableCost otherLayers ≤ sum over dates of tableCost (served X j) plus outsideEdge. Indeed, rewrite by actualSplit and sum the physicalThree and residual tables pointwise. On the stated interior this is equality. For q≤2 the entries vanish by definition. For q=3 the shape cost is bounded by fixedThree, hence by ordered, which is zero by Age.inactive. The rest costs at most zero by interiorTiny. Both arguments are needed since interiorTiny alone treats only rest. Outside inRange the same edgeRow simplification as in Lag.charge applies, using that a date outside this range is either covered or an edge. This proves the displayed bound without a multiplicity assumption.

Multiply by a million, apply Lag.arrange, sum the caps for q=4…28 and use Edge.edgeBound for the remaining dates. By [outsideSigned](../src/Uniform2754FinalBalance21.lean) this yields

    sum outsideDelta ≤ sum caps + L + 9.199 − 2237.61

where L is the upper price of Edge.late in μG. Use the unchanged final room comparison in Lag.pool. There is no further rebate subtraction. Equivalently, the difference between the old ordered sum and the physical sum cancels rebate exactly by orderedExcess. The direct proof can work with a single aggregate bound for sum caps if the numerical omissions were reserved globally. In particular there is no need to assign a shared omission once to every embedding or every date.

## Interior caps

For q≥4 take the disjoint split of deepAt by [deepSplit](../src/Uniform2754OrdinaryHistorySplitThree.lean) and [restSplit](../src/Uniform2754OutsideTripleResidualSplit.lean). The four pieces are shape 3, minor, long and gap. The first uses the whole-cell route in [WholeThree](Uniform2754ChainWholeThree.md). Minor admits a size 4…9 cover by minorWitness. Long uses size at least ten. These two are covered together by the complete sizes in [ResidualSummary](Uniform2754ChainResidualSummary.py) and their separate exceptions. The final bucket groups sizes ≥11, and two repeated endpoints allow at most q+2 sites. The gap term uses the independent [projection](Uniform2754ChainRimPostLagGapOwnership.md).

The [support check](Uniform2754ChainMixedFixCoverage.py) enumerates all 2,025 width/load/date keys in both WholeThree and GapPhase. It checks the 25 load summaries against the required counts for 14,985 complete size rows and all 75 explicit omission debits. The complete and omission sum is 376.5492572784424 μG. The uniform gap column sums to 481.765822787680 under its 482 allowance. The input prices still need their route-specific certificates.

The selector's excess equals the sum of post_i_upper in [the old accounting](Uniform2754ChainCompactWindowLedgerAccounting.csv). That was an extra charge on a projection using pinned post grants. No summand of this new partition calls that projection. The direct prefix retains the actual outgoing bits at departure and prices later reuse from the last spent bit, or uses a wholly separate first-point projection. The pinned-window charge is absent by construction. The argument does not remove any physical exception, per-route reserve, due, cutoff or late payment.
