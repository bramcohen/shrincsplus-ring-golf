# Grouped terminal dots and the Walk cost stop

This is the final test of the rejected [combined plan](WalkCombinedAge2752.md)
at 5,5,3,2. It gives an exact way to remove duplicates before
the cold dot product. It does **not** recover the 1100 seconds
of G4.2.

## Terminal grouping

Fix q. For a seventh-step admission with incoming k, early/late
split e,l, x and the hot tag, put c=k+e+l and N=q−c−x. Keep
only the applicable joined rows as in WalkBill. The remaining
scalar contains the mass, admission coefficient, all common
step factors, and for the broad envelope the shift depending
on e+l. Include the correct denominators in this scalar.

At c, keep the (e+l,l) pair when e+l<6, otherwise one
broad symbol. This fixes the joined vector once the incoming
mode, x, hot tag and cold selector are fixed. For the broad
symbol the target weights have already been replaced by
the common vector with k scaling included in the scalar.
For a narrow pair k=c−e−l is recovered. This step is
applied after the target replacement and after the tariff
ceilings.

Let Y and Z be the two cold limits, including the separate
saturations of WalkAgeCaps on ordinary states, and Z=0
when the selector omits z. Replace Y,Z by min(Y,N),min(Z,N).
A feasible flag choice uses no more than N flags in total,
so the replacement preserves exactly the feasible flag
choices, with their counts unchanged. For r flags at z,
min(Y,N−r) and the remaining clipped z count are unchanged
as well. Thus all candidate polynomials are identical.
Reset the tag at a zero limit. At a singleton limit one
may replace 3 by 2 by the cold argument of WalkTagTrials,
including when the original limit exceeded one. This
operation does not change the hot tag.

Group by the resulting eleven fields

    c, split-or-broad, late-or-zero, mode, x, hot tag, selector,
    clipped Y, canonical y tag, clipped Z, canonical z tag.

Both vectors of the dot product are constant in this key.
For each key sum the nonnegative scalars, then multiply by
the single dot product. Distributing over each finite fibre
and summing the fibres proves equality, independently of the
order of visits. This establishes a grouping of the rational
upper expression. A floating implementation may instead cache
one upward dot per key and use it on each visit. The counter
below leaves the price arithmetic untouched.

## Replay

Use the scripts tree of WalkCombinedAge at 16e20263b. For
each tested q run

    python3 -I -B docs/reduction/scripts/WalkSparseSites2752.py "$tree/docs/reduction/scripts" "$q"

Read the counts line on standard error. The fields after
the load are active projected rank keys, matching nonempty
mask pairs, fee rows, fee cells, eight hot products per
active panel and survivor, join sites after restricting
hot tags to their image, raw dots, dots with broad splits
coalesced on each visited state, and distinct grouped dots.
The rank keys count nonempty terms at active panels and deduplicate their projected indices. The counter merges
widths when the common step applies. The charge model
does not assume repeated scans over a whole input list
are free. For the grouped price to be useful, keys have
to be collected in one pass or generated directly.

Use loads 12,22,21 in that order. SHA-256 of the three
counts lines with LF is
`4fc819847da7218b5e4dbd0a56262ab656a1e72b670ec4cc309abfb8bedcea1b`.
The three numerical reporting lines beginning with the load
and ending with LF have SHA-256
`f0e94fa6cdf1d58faaec33bf682dad0d63cc242b3426210a4b6116316d528166`.
The driver was run with cached inputs and the same compiled
program across the three invocations. At 12 and 22 it gives
the identical per-width digests to WalkCombinedAge. At 21
the three-width total is 11714305567 billionths of one μG.

| q | raw | after broad grouping | after cold grouping | grouped dot seconds |
|---:|---:|---:|---:|---:|
| 12 | 1331283 | 728820 | 239514 | 14.37 |
| 22 | 26245593 | 6320431 | 1754277 | 105.26 |
| 21 | 20624885 | 5303222 | 1510180 | 90.61 |

Use [WalkCombinedCost](WalkCombinedCost2752.md) prices. Per
load take 60 μs times the sum of rank keys, matching mask
pairs, twice the fee rows, join sites and distinct grouped
dots. Add 10 μs per fee cell and 1000 μs per hot product.
This gives 68.93877, 451.45068 and 391.96135 seconds,
**912.35080 seconds for three loads alone**. The estimate
omits admissions, prescribed vectors, support proofs, setup,
the other twenty loads and construction of the groups.
The same first three loads plus the previous setup guess
already exceed 1100 seconds. Even deleting the original
terminal dot component altogether from the dense model would
leave 12773.19630 seconds before setup.

The dot grouping is therefore insufficient for this plan.
Keep the rejection. No kernel performance is inferred from
the wall clock of the numerical replay.
