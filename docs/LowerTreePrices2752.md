# Lazy calls in the three lower trees

At the signing rate z = 2^(16 / 3,744,996),
[`weighted_lower`](../src/TreePriceLower.lean) proves

**E[W · z^(calls₀ + calls₁ + calls₂)] ≤ E[W] · z^236675**

for one lazy traversal of each lower tree under the product sample
described below. Each read of a child entry counts as one call.
Individual runs can exceed the exponential price.

| Tree | Maximum demand | Deterministic call limit | Exponential price |
|---|---:|---:|---:|
| HT0 | 898,520 | 95,406 | 76,684 |
| [HT1](HT1TreeCost2752.md#full-ht1-moment) | 1,090,041 | 101,280 | 81,901 |
| HT2 | 1,328,199 | 101,064 | 78,090 |
| Total | | 297,750 | 236,675 |

The deterministic bound `lower_limit` allows arbitrary dependence
between labels. All estimates assume both input lists of the advertised
length are available at each join. They allow the alternating scan to
run out of entries before reaching its requested number of matches.

## Regular trees

[HT0 and HT2](../src/TreePriceRegular.lean) have two identical child
shapes at each level. At depth 8 all pairs of eight left and eight
right entries match. After s alternating reads the number of matches
is ⌈s/2⌉ · ⌊s/2⌋. Thus 12 reads suffice for 33 outputs and 11 suffice
for 30. All 64 outputs need 16 reads.

The table gives two exponential prices for an entire subtree at one
position. The lower price applies through the stated demand, and the
higher price applies through the full width.

| Depth | HT0 demand through | HT0 prices | HT2 demand through | HT2 prices |
|---|---:|---:|---:|---:|
| 8 | 33 / 64 | 12 / 16 | 30 / 64 | 11 / 16 |
| 7 | 48 / 74 | 87 / 108 | 66 / 105 | 73 / 90 |
| 6 | 100 / 129 | 263 / 285 | 101 / 135 | 272 / 318 |
| 5 | 247 / 293 | 716 / 746 | 243 / 293 | 734 / 773 |
| 4 | 398 / 448 | 1,906 / 1,950 | 406 / 458 | 1,932 / 1,976 |
| 3 | 1,137 / 1,214 | 4,604 / 4,677 | 1,143 / 1,237 | 4,654 / 4,708 |
| 2 | 2,357 / 2,430 | 11,470 / 11,523 | 2,398 / 2,482 | 11,588 / 11,653 |
| 1 | 10,611 | 27,731 | 10,988 | 28,057 |

At each charged join the [parent bill](../src/Uniform2752JoinPrice.lean)
after s reads adds s to the prices for ⌈s/2⌉ entries on the left and
⌊s/2⌋ on the right. [Raw.price](../src/Uniform2752RawPrice.lean)
accounts for the reduction of the raw draws to residues.
Monotonicity lets the kernel check just the stated endpoints.
At the root we charge every possible read and both full child prices.
This gives 2 × (10,611 + 27,731) for HT0 and 2 × (10,988 + 28,057)
for HT2. The two proofs also apply separately to any prefix via
[`Sample.Upper.weighted`](../src/TreePricePrefix.lean).

## Which samples and weights qualify?

The caller supplies a bijection from its finite uniform sample to a
prefix and three independent tree samples. Each tree has an independent
tape of uniform draws at every join with modulus greater than one.
A tree's draw range has size at least 2¹¹⁹ and can differ from the
other trees' ranges. At modulus one the labels are forced.

The weight W is nonnegative. At any outcome with W nonzero, replacing
all three tree samples while holding the prefix fixed must preserve W.
Each root demand must respect its width on that support. It may depend
on all three tree samples. The proof increases the first two demands to
their full widths before including their charges in the prefix weight.
This preserves the weight when replacing the tapes still to be charged.
The last demand can then use the adaptive one-tree bound.

The caller still needs to justify the sample split, materialized lists
and actual cost of the signing traversal. Additional traversals or
other signing work require separate charges. A compression-block bound
must also pay the [extra blocks of longer queries](../src/HonestCompressionBlocks.lean).

Run `lake build +TreePriceLower` to check both regular trees and the
combined estimate.
