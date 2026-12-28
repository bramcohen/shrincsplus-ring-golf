# Diagonal weights at the reset to age one

## Approach

For the 2,752-byte [terminal reuse replay](LateDirectTerminalReuse.md)
change only the continuation at blocks 1 through 9. Write j = k+d.
Retain the old detail calculation up to j = 6 and the old pool
calculation above 10. For 7 ≤ j ≤ 10, keep the successor age, counts
and rounded z from the detail calculation. Increase its first tag to
2 if the first cohort is nonempty. Use diagonal weights for the
parent rate list and the pooled rates for each outgoing bit.

## Estimate

Run `python3 -I -B docs/reduction/scripts/late_direct_middle.py`.
In a load-20 screen before rounding levels the worst opening ratio
was 1.006854 for the first diagonal degree j = 6 and 0.998653 for
j = 7. At j = 7 replacing the entire successor by a pool state was
too loose by a factor exceeding 1,900. Keeping its counts matters.

All 66 openings pass with minimum margin 1,347 ppm at load 20.
The replay visits 568,739 fine rows and charges 671,836,027 high
direct ticks. Including the other three charges gives 1,162,569,580,
leaving 37,001,364. The number of fine states barely changes.
The potential saving comes from evaluating fewer splits at each state.

## Math for the proof

Fix a parent of age a and counts k,x,y,z. For 7 ≤ j ≤ 10 the
successor depth is always 1. At outgoing count s its other counts
are j−s, 0 and

    min(n−j, 4·ceil((x + (z if a = 1 else y))/4)).

Both inherited tags are zero. If j > s, monotonicity in the
new first tag follows from the [tag comparison](LateDirectTags.md).
When s = j the successor has active count at least 7, so its next
transition must also reset to age one or take the pooled suffix.
The age-one bands and invoice ignore its first tag. Neither successor
rule in this case copies that tag. Hence setting it to zero preserves
the charge. Compare to the reference recurrence before lifting and
rounding stored rows.

The gain now depends only on j, the new last count, the outgoing
bit and s. Apply the [diagonal coefficient comparison](LateDirectInvoiceCut.md)
to this range only. For each degree d the multiplier is the coefficient
of Zᵈ in the product of 1+max(aᵢ,bᵢ)Z over the original band pairs.
The inner sum uses the checked pooled prefix bank at (k,d), keeping
both bit values separate. The argument is additive over disjoint
degree ranges, with no subtraction of two upper bounds.

In computing these coefficients let h = D/2048 and m = y+z for
ages two and three, or m = z for age one. There are m band factors.
For age one the first min(2,z) have maximum 4h. For age two the
number with maximum 4h is the sum of the indicators for y positive
with second tag 2, and z positive. For age three the z indicator
also requires last tag 2. All other band maxima are h. The remaining
n−k−x−y−z factors have both components equal to old.
