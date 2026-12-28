# Pairing the exceptional return with up to 28 originals

The two-unit return comparison in [Return rate §3](ThreeGridReturnRate.md) has enough room through row 24. Keep one extra restriction from the [least-index rule](ThreeGridChanges.md) until after pairing. This bounds the number of nonsilent inner choices by **two**, independent of the number of simultaneous aliases. It also works with the [idle adjustment](ThreeGridOuter.md).

## Restriction to keep

Let s be the source of an exceptional singleton send and put v=s+1. For n originals, let K be the k≥1 exceptional labels and let b be the number of nonsilent aliases at v. Here nonsilent means a singleton visit, singleton send or entry into alignment. Count the v alias of an alignment even if the word transition processing it lies in the next word.

At fixed target let Δ be the helper minus target at v and let σ be one minus twice the target bit at v. Split the b labels into two classes.

* A singleton visit or send has 2Δ=σ modulo 2049.
* An alignment entry has 2Δ=−σ modulo 2049.

Inside either class the entire site at v is common because doubling is invertible. Hence the two children offered there are common. If one of these labels covers the inner child for date s, every label of its class does. The actual choice in the plan must be the least original index among all covering labels. In particular a nonsilent choice has to be the least index in its own class.

Keep just this necessary test, discarding comparisons against the other class and silent labels. Class membership uses the retained kind only. The test therefore survives replacing geometric rates by target-independent upper bounds and charging the sign halves. No extra independence of the inner tests is assumed. No first-index test is needed for a silent choice.

## Erasure comparison

Use the same positive labelled histories, fixed ranks and increasing order of sources as in Return rate. With widths 16, 32 and 64 start at 7, 6 and 5 respectively. A first alias cannot be earlier. Stop when the return at s+10 would be past the last possible alias. A centered departure is unit and cannot be an exceptional source. The source is strictly before the original miss for these cuts.

Changing a source send to a visit preserves its own class at s, including the least-index test of a selection at s−1. Its gap-nine formal return retains the same kind. An erased silent inner never belonged to either class at its alias, and a removed outer at v was not an alias there. Thus the extra test is preserved at every other selection. As in the pilot, retain only the necessary simultaneous exclusions for the outer at an unprocessed date. Keep explicit outer identities through this comparison if they will later be tracked.

When the all-send direct test fails, erase the selected pair at s. If the inner is nonsilent there are at most min(2,b) choices to restore it. All b aliases and the k exceptional labels are excluded as outer identities by their doubled differences. Consequently there are at most

    min(2,b) · (n−k−b) ≤ 2 · 26

ordered choices (zero if b=0). Keep the older 28² bound for silent choices. The outer costs at most 1/128, and the silent alias with its prescribed turn and possible following increase costs at most 1/256. Allow loss of an idle factor q on each of the two labels. The total ratio to the erased term is at most

    (52/128 + 28²/(128·256)) / q² = 881 / (2048 q²).

For q≥19/20 this is at most 0.476650, below the available 1−2^(−k). The [first-alias idle cap](ThreeGridIdleRebate.md) satisfies this condition for all three widths through site 27. Indeed per site the excluded probability is bounded by 3/2 times the different-owner site ceiling. At v≥7−index the latter is at most 1/1920 since w·2ᵛ is a power of two at least 2048 and w≥16. There are at most 23 sites, so even 1−23·3/(2·1920) exceeds 19/20.

The direct-success comparison is unchanged. After all comparisons drop the extra least-index test and enlarge the selected sets as before. Thus this refinement requires no new index field in the word calculator.

This resolves the dependence on n in the pairing step. It assumes the same per-insertion bounds, exclusion geometry and compatible terminal payments as in [Outer](ThreeGridOuter.md). In a restart or extra-marker application those hypotheses still need to be checked. In particular, on wider rows use the actual earliest double-unit release when choosing a site cap. The width-16 breakpoints in Reserved need not apply.
