# Lower-tree shortages at 2,752 bytes

[Uniform2752JoinTails.lean](../src/Uniform2752JoinTails.lean) connects the
24 public pair certificates to the last three rows of the
[count-screen calculation](CountScreen2752.md). A tree produces the offers
for the **next** layer. The few-time search feeding HT0 is separate.

| Tree | Next layer | Root offers | Local exponent e | Match-count allowance |
|---|---|---:|---:|---:|
| [HT0](../src/Uniform2752CapsHT0.lean) | HT1 | 898,520 | 41 | 2⁻³³ |
| [HT1](../src/Uniform2752CapsHT1.lean) | HT2 | 1,090,041 | 46 | 2⁻³⁸ |
| [HT2](../src/Uniform2752CapsHT2.lean) | HT3 | 1,328,199 | 52 | 2⁻⁴⁴ |

`pair_bound` uses all eight certificates per tree. The width at depth
`d + 1` supplies both child counts for the threshold at `d`. The root
width equals the next row's offer count by `root_offers`.

## From the candidate shapes to root shortages

[Uniform2752TreeSites.lean](../src/Uniform2752TreeSites.lean) numbers each
level from zero on the left. `layout` checks the modulus, child width and
cap at every charged position in [the three trees](../src/Uniform2752Trees.lean).
HT0 and HT2 use all 255 sites. HT1 uses 247. Its last eight positions at
depth seven (120 through 127) are full joins. `bounded_ht` rules out
additional charged joins below these eight levels.

[Uniform2752TreeSupply.lean](../src/Uniform2752TreeSupply.lean) computes
the output count from local match counts. Each leaf supplies its declared
width. If either child falls short, its parent returns zero. Otherwise the
parent keeps up to its cap. A full join matches every pair, including the
cases where the HT1 cap equals the product of the child widths.

For arbitrary match counts, `Trees.root_short` proves that the root misses
its offer count exactly when at least one charged site misses its cap.
There is no need to charge the ancestors of a short child separately.
For the fixed address sets below, `Trees.shortage_le` gives the three
match-count bounds in the table and `Trees.cover` accepts a separate
failure event bounded by 2⁻⁸⁶.

The signer must still supply the leaf counts, realize the input sets and
match counts, and follow the stated cap and stopping rules. Check the
count model with `lake build +Uniform2752TreeSupply`.

## Fresh draws and shortened branches

`Draw.short_le` conditions on a prefix that selects two disjoint sets
of addresses with at least the certified child counts. A fresh uniform
residue at each address then gives a probability of at most
1023 / 2^(e + 10) for too few matches. A position with inadequate inputs
cannot be charged by this test.

Each site may augment the finite sample space with independent padding.
The event on the original space must imply the test for every pad value.
This lets a sample with power-of-two cardinality support a test with, for
example, 124 residues.

The first eight depths of a binary tree have 255 positions in total.
`any_short_le` allows any subset, including shortened branches. It uses
a union bound, so events at different positions can depend on each other.
The total is at most 255 × 1023 / 2^(e + 10), below 2^(8 − e).

## Reduction modulo b on a fixed set of addresses

`Fixed.any_short_le` proves the match-count allowances in the table above
for every choice of fixed address sets of the certified sizes. The tape
consists of independent uniform draws in [0, N) with N ≥ 2¹¹⁹. Within
each join the two sets must be disjoint. Different joins may share
addresses.

With modulus b, `residueDraw` swaps the residue of each raw value with
a uniform pad inside each complete block of b values. The swap is its
own inverse. In the final incomplete block it does nothing.
`short_of_residues` transfers shortages to the padded test when all selected
addresses lie in complete blocks.

The chance that a given draw falls in the incomplete block is at most
b/N. The largest child width is 10,988 and the largest modulus is 512.
With at most 2⁸ positions, fewer than 2¹⁵ selected addresses per position
and b ≤ 2⁹, `Fixed.any_incomplete_le` gives a total at most 2³² / 2ᵏ for
N ≥ 2ᵏ. This is 2⁻⁸⁸ at 120 bits or 2⁻⁸⁷ at 119 bits. Even the larger
charge fits alongside the 255 local bounds within 2^(8 − e).

## What remains

`Cover.loss_le` requires a cover of the failure event by the priced tests,
a remainder of at most 2⁻⁸⁷ and a separate event of probability at most
2⁻⁸⁶. `Fixed.cover` supplies the first two terms for the fixed-set model.
`Cover.search_le` adds the two independent-draw miss fractions from
[search_bound](../src/Uniform2752Search.lean) for every allowed carry.
The resulting sum fits the corresponding [stage bound](CountScreen2752.md).

To apply this to the signer, identify the actual sites, widths, moduli,
address choices and fresh draws, establish the failure cover and its
separate allowance, and justify the draw model for the two miss fractions.
The certificates alone do not establish those premises.

Run `lake build +Uniform2752JoinTails` to check the result.
