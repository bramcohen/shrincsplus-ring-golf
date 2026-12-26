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

## Adding the owner tree

[OwnerMenuPrice](../src/OwnerMenuPrice.lean) prices one traversal of the
owner tree used by the [signer's on-demand menus](SignerImage2752Run.md#generating-owner-entries-on-demand).
Its `profiles` theorem checks every input width and modulus against
`Uniform2754.Shortage.profile`. For t roots requested from an owner,
let u count the reads at the full join on the two half lists. For
each read pay eight calls and charge eight per distinct quarter
needed to make those halves. The first ⌈u/2⌉ halves on the left
and ⌊u/2⌋ on the right each use an all-match join on two lists of
five quarters. The resulting formula `menu_eq` uses the alternating
order, so it charges each cached chain once. The modulus-256 parent
charges one additional call for each owner root it reads.

At each charged join the tape supplies a fresh independent pair of
uniform residue lists. [JoinPrice.compose](../src/Uniform2752JoinPrice.lean)
prices the two adaptive child requests. The table gives the kernel-checked
prices for each subtree through the stated demand and then through
its full output width.

| Owners | Output width | Modulus | First tier through | Prices |
|---:|---:|---:|---:|---:|
| 16 | 616 | 1 | 576 | 544 / 560 |
| 16 | 1,183 | 256 | 1,139 | 2,199 / 2,220 |
| 32 | 274 | 1 | 213 | 368 / 416 |
| 32 | 162 | 256 | 144 | 1,158 / 1,206 |
| 32 | 1,183 | 16 | 1,139 | 2,597 / 2,606 |
| 64 | 211 | 1 | 147 | 320 / 368 |
| 64 | 77 | 256 | 54 | 908 / 996 |
| 64 | 162 | 16 | 144 | 1,935 / 1,969 |
| 64 | 1,183 | 16 | 1,139 | 4,150 / 4,158 |

[OwnerMenuBound](../src/OwnerMenuBound.lean) charges all reads at
the two modulus-512 joins and the modulus-128 root. Given the last
price b at width 1,183 this costs
`19,334 + 2*(4,638 + 2*(2,366 + 2*b))` including the subtrees.
[OwnerMenuWeighted](../src/OwnerMenuWeighted.lean) proves
`weighted_four`. It adds the owner exponent to 236,675 at the
same signing rate, even when all four demands depend on all tapes.

| Owners | Owner exponent | Combined exponent |
|---:|---:|---:|
| 16 | 55,834 | 292,509 |
| 32 | 58,922 | 295,597 |
| 64 | 71,338 | 308,013 |

This needs a fresh owner sample independent of the three lower samples,
the same prefix stability across all four and an owner demand at most
722,181. The model assumes lists available up to the stated caps.
The image still needs a connection from the actual cache, queries and
read order, including shortages and any second pass. The exponents
exclude the separate offer HASH calls, extra charges for double
tips, ring rows below the menus and other signing work. They do not
establish the full signing moment for each key.

## Compression charges for one traversal

[OwnerMenuBlocks](../src/OwnerMenuBlocks.lean) adds the fixed cost of
generating all lower WOTS chains once, with one PRF call per leaf and
one more per group of up to 12. The step counts use the sum of the
local widths minus one per chain in `CountScreen.layer`. The PRF
charge is `Alt131.prf`, as in the HT3 setup model.

| Layer | Leaves | Steps per leaf | Setup blocks | Extra tip blocks at most |
|---|---:|---:|---:|---:|
| HT0 | 512 | 1,113 | 570,411 | 0 |
| HT1 | 992 | 924 | 917,683 | 2,976 |
| HT2 | 512 | 1,113 | 570,411 | 4,096 |

Each child entry already costs one block in `calls`. A tip read
costs a second block on HT1 and HT2. The recursive `tipReads` follows
the same demands as `calls`. On any valid tree it is at most the sum
of the leaf capacities. In particular this counts all the tips on
HT1's short branch. The extra allowance totals 2,065,577 blocks
including setup.

At the signing rate z, `weighted_blocks` bounds E[W · z^blocks] by
E[W] · z^p for each profile under the sample assumptions above.
These are bounds on exponential moments. Individual traversals can
cost more than p blocks.

| Owners | Four-tree exponent p including setup | Remaining k under the strict test |
|---:|---:|---:|
| 16 | 2,358,086 | 591,264 |
| 32 | 2,361,174 | 588,176 |
| 64 | 2,373,590 | 575,760 |

[OwnerIssuePrice](../src/OwnerIssuePrice.lean) combines this estimate
with the [four strict offer laws](CountScreen2752.md#pricing-strict-searches-on-issued-draws).
With a retry price of z^2,500,000, `Allowance.strict_iff` allows
p + k ≤ 2,949,350 for all non-offer work in the issue price. The last
column gives the largest k for these particular choices of p.

On draws issuing a signature, `strict_issue` requires the non-offer
charge to be covered by `blocks` plus a prior charge. The stable
weight W must dominate z^prior there and have mean at most the
probability of issue times z^k. This keeps the cost of selecting
issue draws in the bound. The theorem gives an issue quote and
the numerical continuation test. Applying them to the image still
requires the charge and sampling comparisons, the prior weight
(including the remaining ring work), the four scan laws, and the
skip, retry and setup bounds for the actual loop.

Run `lake build +OwnerIssuePrice` to check the four-tree estimates
and the conditional issue calculation.

### Pricing tree-dependent issuance

[`strict_issue_charged`](../src/OwnerIssueGate.lean) (namespace `Uniform2752.TreeCost.Owner`)
covers every issue by the pre-tree non-skip event. For charged mass C,
issue mass A, floor f and retry cap c, C ≥ f and C − A ≤ c give
C ≤ A z^δ whenever f ≤ (f − c) z^δ. The absolute rates pay δ = 5
blocks and the two history rows pay δ = 1. Thus a charged prior moment
priced at j blocks consumes j + δ of the room above. The proof requires
a prefix-determined gate and prior, a charged moment quote, issue-only
demand bounds and coverage, and the scan laws. Issuance can depend on
all four tapes.

[OwnerIssueFrame](../src/OwnerIssueFrame.lean) supplies the one-block
selection bound for the joint draw in the paid loop. On a ready visit,
the salt answer and existing history determine whether the digest
selects a place. Replacing the outside table preserves this decision.
The selection bound uses the existing history-dependent skip and
retry estimates, including the first-slot condition.

In the strict test the 16, 32 and 64 owner profiles therefore allow
591,263, 588,175 and 575,759 blocks respectively for the charged prior
at this selection price. Applying this to the image still requires the
ready-state and loop hypotheses, a fresh tree split retaining the salt
answer in its prefix, the charged prior estimate, the cost comparison
and the four scan laws. The argument controls the total mass. It
does not assume a minimum chance of issuance on each prefix.

Run `lake build +OwnerIssueFrame` to check the gate and joint draw.
