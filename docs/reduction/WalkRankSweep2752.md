# Separate prices for the rank change and pooling

Use the same ceiling argument, cache restriction and degree
optimization as [WalkPooledSweep](WalkPooledSweep2752.md).
For each load q=6 through 28 in increasing order run with
tree at 16e20263b66ee82e459e610b0eb725df6083e9d2

    python3 -I -B "$tree/docs/reduction/scripts/SourceHotCap2752.py" "$q" 1 --rank 6 5

The 23 decimal-load result lines with LF have SHA256
`59ed6f10e3038acf7ee547290223be17c7ee5365c8f00b37067b27e504f005e0`.
For each load in both runs the reported total minus its increment
equals the sum of the corresponding triple in RetainRefinedCaps2752.
This checks the common reference even where the panels differ.

Sum the separately rounded charges over all 69 widths and loads.
In billionths of a μG the rank change R alone gives 114330920217
against 113464697411, an increase of **0.866222806 μG**. For pooling
P on R take the joint result minus the R result, giving

    114388820784 − 114330920217 = 57900567.

Thus the conditional increment is **0.057900567 μG**. It has
no standalone interpretation on a different rank policy.
The sum of the increments telescopes to 0.924123373 μG.

With the direct change D and without P the combined charge is

    1016601808000 + 114330920217 + 1382519568 = 1132315247785.

This leaves 3.684752215 μG under 1136, or 3.626851648 with P.
Both use the aggregate criterion of RetainSharedBudget and require
the evaluator comparisons. Neither is a validation of the old
per-width limits. The rank-only cost must include all 78347969
fee sites when comparing with a model that includes terminal work.
