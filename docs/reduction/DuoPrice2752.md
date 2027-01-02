# Heavy. Keep the paired endpoint rows

The margin in the header of Uniform2752HeavyBillParts is already
about 118 μG. HeavyPooledTicks2752 gives a way to use it on a single
deep sum. The following sharpened version keeps the installed inputs.

## Reuse the stronger scalar comparison

In Uniform2754PairedHighCaps use sufficient with four = false,
checkedRows Duo.joined, mediumEquiv Menu.mediumDone and wideDone.
This is the same proof path as within109 up to the last rounding.
Use compare.2.2.2 directly. It bounds predicted false by
108586245 / 1000000. After scaleBill, the unscaled both contribution
is at most (108586245 / 1000000) * 4002 / 4379. Therefore the integral
deep allowance at 71358/100 becomes

    floor ((71358/100 - 108586245/1000000 * 4002/4379) * 2^20)
      = 644184528.

This is 396502 more ticks than the previous pooled bound and 124159251
above the old four-row cap. Keeping sweep, failure and final fixed
permits R + M ≤ 523634679. The proof uses only rational arithmetic
after the existing comparison. No extra rate tables are required.

## Spending the slack on fewer paired endpoints

For each width retain a subset of the original local endpoints plus
50 and 73. For q in the charged range choose the least retained
endpoint at least q. This exists by edgeCut. The proof of sufficient
uses only coverage q ≤ endpoint, the corresponding HighRow.Upper and
nonnegative weights. Repeat the tier and Paired.limit comparison
there with that endpoint. For a local row use the same bySlices and
startsFit proof restricted to retained rows. For 50 and 73 keep the
existing medium and wide proofs. Sum with the same largeMonotone and
scaleBill steps. Proving a bound for an old smaller endpoint is
unnecessary once it has no consumers.

At 5e5a8d2f5 the script scripts/DuoPrice2752.py reads Caps.price,
including its distinction from the separate Budget.price. It uses
the exact weights of Uniform2754WorkerThreeEarly and reproduces the
scaled baseline 108.58624452149651 within the proved bracket. Only
displays use floating point. With the old deep bound 520025277,
the most local endpoints that can be removed in this family is two.
The unique feasible pair is width 32 at q=30 and width 64 at q=34.
Their next endpoints are 34 and 44. Combined charge is approximately
653.961902381 μG with 62514106 whole deep ticks to spare. The other
six individual removals each add over 154 μG. Removing more endpoints
cannot reduce cost since Caps.price increases along each retained list.

This is poor value for the slack. Width 16 still uses q=30 and
widths 16 and 32 still use q=34. Thus shared continuations at both
loads remain. The two width-specific groups of files matching
Uniform2754PairedHighQ30B1U32*Packed2752 and
Uniform2754PairedHighQ34B1U64*Packed2752 total only 12806 raw bytes.
This count excludes shared bundles, wrappers and unmeasured secondary
effects. No packed credit is warranted. Prefer the sharper scalar
comparison and reserve the margin for a cheaper deep supplier.
