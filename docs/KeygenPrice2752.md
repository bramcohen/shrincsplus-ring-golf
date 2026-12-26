# Keygen search prices at 2,752 bytes

The 380-block margin belongs to an earlier row. The 17-block margin
in the checklist comes from a private calculation. The
[full HT3 sample](#full-ht3-sample) meets the search price test
allowing 18 extra blocks for the comparison with the actual scan.

## What changed

[Search.profiles](../src/KeygenSearchBudget.lean) separates the fixed
work from the search. All exponents count compression blocks at
`z = 2^(16/395263)`. A block of exponent is an allowance in the
exponential moment. Individual executions can cost more.

| Term | Earlier Alias29 row | 2,752 scenario |
|---|---:|---:|
| Chain leaves | 412 | 412 |
| Search tips | 206 | 412 |
| Nonroot search nodes | 410 | 822 |
| Fixed prefix | 381,959 | 381,135 |
| Final root calls, even after a miss | 3 | 3 |
| Exponent left for the search | 13,301 | 14,125 |

[Alias29Concrete.keygen](../src/Alias29Concrete.lean#L50) subtracts the
410 nodes from `Alt131.tree 3 = 382369`. Its row-7 search count adds
them back exactly once, along with a premium of 12,511. The resulting
exponent is `381959 + 12921 + 3 = 394883`, matching
[Cycles.fixed](../src/Alias29Cycles.lean#L73) and
[Signing.keygen_le](../src/Alias29Powers.lean#L79). At scale 2⁶⁴,
[old_iff](../src/KeygenSearchPrice.lean) independently checks that
the [row-7 numerator](../src/Alias29Fees.lean#L378) plus one unit
requires a whole search exponent of at least 12,921. Its underlying
table proof is excluded from the public build.

The scenario uses the [412 five-entry leaves](../src/Uniform2752TopScan.lean),
[clipped widths](../src/Uniform2752ScreenCensus.lean) and
[single-call HT3 leaf](../src/VerificationStages.lean#L15). Charging
one block per chain step and keeping [Alt131.prf](../src/Alt131.lean#L121)
gives `412 × (923 + 1) + 447 = 381135`. [Top2752Blocks](../src/Top2752Blocks.lean)
proves 380,723 compression blocks for the retained leaf program.
The scan includes the other 412, one first draw per tip. The
implementation still has to match this accounting.

With that prefix, exactly 17 whole blocks spare would mean a minimum search exponent of
14,108. The implied premium is `14108 − 822 = 13286`, an increase of
775 over the old row. For comparison, the [archived pilot](archive/Uniform2753Frozen.md#parameters)
used an increase of 559, which would leave 233. The public arithmetic
does not identify the source of the 216-block difference.

## What the search proof needs

[Search.tree_cost](../src/KeygenSearchBudget.lean) gives the table moment
in `KeyEvidence.cost`. [Local.search_budget](../src/KeygenSearchBudget.lean)
combines it with the local machine paths and their cycle limit.
Supply a uniform table covering the tree, a possibly padded change of
sample space, and the fresh draw witnesses for all 411 joins.

* On good draws, account for the tree by the fixed prefix, any extra
  blocks, and an early search charge. Bound the average of
  `z^early`, with zero on other draws, by `r / 2^64`.
* On the remaining draws, show a site shortage or two equal full values
  within one site's draws. A root miss with an
  [EmptyRoot](../src/Uniform2752TopKey.lean) witness implies a shortage.
  Bound the search blocks, including repeated reads, by the two passes
  over both child lists, totaling 119,140. The address count alone
  does not supply this block bound.
* [Top.charge](../src/KeygenSearchCharge.lean) bounds the exceptional
  contribution by one unit of 2⁻⁶⁴. The probability is at most
  `717 / 2^142 + 411 / 2^89`, and the price multiplier is at most 32.
  No independence across sites is used.

The sufficient test for `e` extra blocks is `e ≤ 14125` and
`(r + 1) / 2^64 ≤ z^(14125 − e)`. The
[checked integer thresholds](../src/KeygenSearchPrice.lean) use outward
rounding after raising to the budget power.

| Extra blocks | Largest allowed numerator r |
|---:|---:|
| 0 | 27,418,267,201,808,258,587 |
| 17 | 27,405,192,113,392,685,956 |
| 18 | 27,404,423,184,749,043,828 |

The independent sample meets the threshold for 18. Relating its
price to the machine's actual lazy search remains open.

## HT3 root reads

At the keygen rate, [`RootRead.root_moment`](../src/TopReadSearch.lean)
proves **E[z^s] ≤ z^1293**, where s counts entries read at the root.
The [candidate row](../src/Uniform2752TopScan.lean) has two ordered
lists of 7,183 entries. The scan alternates, starting on the left, and
stops at the first equal pair modulo 524,288 or after all 14,366 reads.

The inputs come from a uniform table of 256-bit answers. A
[`Pool`](../src/Uniform2752AnswerBits.lean) reserves the low fields at
distinct addresses. The two lists must use distinct slots across both
lists. Their order and locations may depend on the high bits and all
answers outside the pool. Holding this view fixed leaves the 19-bit
root labels independent and uniform.

The [tail bound](../src/TopReadTail.lean) charges a full pair of reads
even when the left entry finishes the scan. After n complete rounds
the probability of still needing a read is at most
`((d² + n²) / (d(d + n)))^n` for d = 524,288 and 0 ≤ n < 7,183.
[TopReadPrice.lean](../src/TopReadPrice.lean) sums these tails at scale
2⁶⁴, rounding up. [TopReadRate.lean](../src/TopReadRate.lean) checks
the conversion to the keygen rate.

For the 14,108 test, `RootRead.good_price` gives a sufficient condition.
For every s from 0 to 14,366 the two children must supply prefixes of
lengths ⌈s/2⌉ and ⌊s/2⌋ with combined price at most `z^(11510 + s)`,
averaged over the view with zero contribution when the lists are
unavailable. On good draws the lists must be available and the early
charge must be at most s blocks plus that child cost. The proof sums
the resulting `z^(11510 + 2s)` over the same root read count. Proving
the child bound and the comparison with a keygen execution remains
open. The 17-block margin is conditional on these and the other
hypotheses above.

## HT3 child scans

[TopChildGrid.lean](../src/TopChildGrid.lean) bounds the read count
`s` of an alternating join for **every** request for `t` matches.
On two independent ordered lists of `C` uniform residues modulo `m`,
`Paid.moment` proves **E[z^(2s)] ≤ z^(q+t)**. The scan counts equal
pairs of positions and can exhaust both lists. At zero demand it
reads nothing. These are the [nonroot rows](../src/Uniform2752TopScan.lean)
with modulus greater than one.

| Heap positions | m | C | q |
|---|---:|---:|---:|
| 2–3 | 256 | 1,492 | 1,053 |
| 4–7 | 128 | 543 | 526 |
| 8–15 | 56 | 263 | 235 |
| 16–31 | 32 | 180 | 140 |
| 32–63 | 16 | 144 | 80 |
| 64–102 | 16 | 140 | 80 |

Each certificate checks an affine upper bound on `z^(2s)` in the
number of possible pairs, ⌈s/2⌉ × ⌊s/2⌋. It rounds powers upwards at
scale 2⁶⁴. [Reuse.envelope](../src/Uniform2752ReuseLines.lean) and
[Reuse.overhead_ok](../src/Uniform2752ReusePrefixFee.lean) bound the
expectation of that line, including the excess matches on a last read.
The certificate checks the resulting intercept and slope against
`z^q` and `z^q (z−1)`.

[TopChildPrice.lean](../src/TopChildPrice.lean) connects the chronological
scan to `Pair.used`. With independent child samples whose prices for
`u` entries are at most `z^(a+u)` and `z^(b+u)`, `Paid.join` gives
`z^(a+b+q+t)`. One of the two blocks per read pays for the entry
itself and the other covers the variable part of the child's cost.

`seven_price` proves the 14,108 price test on an independent product
of the seven label-tape pairs at positions 1–7. It charges one
block per read there and one per request sent to positions 8–15.
It includes another 7,300 blocks in the exponent because the rows
at positions 2–7 consume `2 × 1053 + 4 × 526 = 4210` of the 11,510.

[TopChildRaw.lean](../src/TopChildRaw.lean) proves the same q = 235
for all demands on 526 independent uniform 120-bit fields reduced
modulo 56. A residue has at most ⌊2¹²⁰ / 56⌋ + 1 preimages.
The resulting bound on the probability ratio of a whole list is
at most 1 + 2⁻⁶⁴. Starting each grid at 2⁶⁴ + 1 instead of 2⁶⁴
pays for this factor on positive demands. At zero demand both laws
give zero reads. No assumption about uniformity after filtering or
conditioning on success is needed for this unfiltered estimate.

Iterating the displayed bounds through the remaining levels would
exceed the allowance. The [full calculation](#full-ht3-sample) prices
all levels together. The seven-join
calculation covers the alternating reads in the lazy phase only. A proof
for the [image](../generators/ht3_image_2752.py) still has to compare
the samples and charges with the generated code, including any switch
to batch completion and filtering of equal full values.

## Grouping the all-match levels

[TopDeepGrid.lean](../src/TopDeepGrid.lean) includes the cost of both
modulus-one levels in the grid for their modulus-16 parent. The
[exact full-join count](../src/TreeCost2752.lean) takes the first
prefix with enough pairs, capped by the available lists. It accounts
for every requested entry, including the first draw at each leaf.

For every demand t on independent uniform label lists, the resulting
moment is at most `z^(70+t)` at positions 52–63 and 64–102. At position
51 the left child is position 102 and the right child is all-match.
Reserving the left child's marginal cost in the grid gives 73, then
adding its 70 gives `z^(143+t)`.

For comparison, stacking these constants with the higher rows would
give `8×235 + 16×140 + 19×80 + 73 + 12×70 + 39×70 = 9283`. With the
412 first draws already included in the fixed prefix this would require
8,871, still 1,571 over the 7,300 allowance. The previous stack needed
9,800 before even charging the all-match levels. This comparison is
arithmetic on the local estimates. The executable budget remains open.

## Full HT3 sample

[`Allowance.search_price`](../src/TopAllowanceTree.lean) proves

**E[z^(reads − 412)] ≤ 27,403,783,157,529,346,291 / 2⁶⁴.**

This meets the 14,107 test in [Allowance.permit](../src/TopAllowanceBudget.lean)
with room for the exceptional contribution.
It closes the numerical gap in the independent model by allowing the
price per requested entry to vary with demand at every level, including
both root children. It does not need the separate 7,300 allowance.

`schedule` checks every modulus, child cap, target and leaf against
[the HT3 heap](../src/Uniform2752TopScan.lean). Each nonroot join
takes independent fresh 120-bit fields for both complete input lists.
The root takes independent uniform 19-bit labels. Each
[alternating scan](../src/TreeCost2752.lean) charges one block per
read, including the case where a scan exhausts the lists. With demand
one at the root, each positive request must read both children at
least once. `reads_eq` subtracts exactly one draw per leaf for the
first draws already in the fixed prefix.

[TopAllowanceBound.lean](../src/TopAllowanceBound.lean) checks a
collection of lines at each distinct shape. The expense at s reads
includes the two child prices at ⌈s/2⌉ and ⌊s/2⌋. A line must dominate
this expense at every s as a function of the number of possible pairs.
Where the line has slack, the proof uses it to pay for some of the
extra matches on the last read. It sums only the binomial excess above
that threshold. The threshold can differ at every s. The resulting
lines in the demand t are each valid across the entire range, so the
proof takes their minimum at each requested length.

[TopAllowanceSample.lean](../src/TopAllowanceSample.lean) accounts
for reducing the 120-bit fields modulo each row's modulus, including
56. [TopAllowanceRoot.lean](../src/TopAllowanceRoot.lean) sums the
increments in the combined price against the root tails over all 7,183
rounds at scale 2²⁵⁶. It includes the price at zero demand. The
[final check](../src/TopAllowanceCheck.lean) uses a lower bound for
z^412 when removing the first leaf draws.

Run `python3 generators/ht3_allowance.py` to render
[the checked rows](../src/TopAllowanceRows.lean) and
[their composition](../src/TopAllowanceLayers.lean) from
[the integer witnesses](../data/ht3-allowance.txt). Each triple gives
the demand intercept, slope and pair-grid intercept scaled by 2⁶⁴.
Lean checks the coefficients independently of how they were chosen.

## From the sample to the budget

[Top2752Blocks](../src/Top2752Blocks.lean) checks the length of the
coefficient, ordinary chain and folded chain queries. For every fixed
hash, both `Top.root` and `Top.cached` cost exactly 380,723 compression
blocks plus the scan on the actual terminal triples. In particular,
retaining the marks costs no extra compressions.

[Local.allowance_budget](../src/TopAllowanceBudget.lean) applies the
sample price when the plan uses `Top.root`. The fixed charge includes
the first draw of each tip. The complete accounting is

    380,723 + 412 + 18 + 14,107 + 3 = 395,263.

The 18 blocks are an allowance in the exponential moment test. The
sample assumes complete independent lists. Projecting a uniform
product onto that sample and zeroing excluded draws preserves the
upper bound without conditioning on success.

The application to the image still needs its local machine paths,
cycle bound, table coverage, fresh draw witnesses and product split.
For good draws it must compare the scan with the raw read count
plus at most 18 blocks. For the other draws it must prove an
exceptional event and bound the scan by 412 + 18 plus the two passes.
These comparisons include repeated reads and multi-block calls.
