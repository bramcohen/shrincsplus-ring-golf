# An exact matching pilot with released labels

[Reproducer](scripts/JointReleases2752.py) uses rational interval counts
and permutes unused labels by falling factorials. The object counted is
a sum of labelled positive prescriptions. Overlaps between assignments
count with multiplicity. No claim is made that these five requests alone
specify a complete interior event.

## A tight chain

Fix width 64, target owner zero and zero turns. At D₅, D₁₅, D₂₅ and
D₃₅ the requested point is 1025. At 44 take any of the six guard shifts.
A fresh helper starts uniformly on 1 through 63. Write B=2048. Each
transition contributes B times its probability of hitting the point.
From 1025 after ten turns, 2¹⁰·1025 is 512 modulo 2049, so the required
suffix to hit 1025 is 513. The scaled price is 2, giving excess 1.
From the last 1025 after nine turns the base point is 256. Shifts
512 and 513 cost 4, giving excess 3. All nonadjacent lags exceed ten,
hence their price is at most one.

Expand each root transition into its cap at one plus its excess. With
all four excesses selected only the constant label assignment survives.
The first prescription hits exactly once among 63·32 fresh prefixes.
The sum over the q possible labels thus costs (64q/63)·1·1·1·3, exactly
the product of the first basic price and the four head charges.
This gives 50 positive ties, two shifts at every q from 4 through 28.
It also shows why a matched head must use its actual predecessor label.

## Releases and numerical checks

Test four initial conditions. Use no initial labels, one released on
date 5, one released on date 35, or four released on 5,15,25,35.
Each such label follows the target until taking the opposite bit into
position one on its release date. The run probabilities are outside
this comparison. Its label cannot be used through the release date
because the simultaneous request is at 1025.

At each step try every previously used label and one new fresh label.
Retain the previous record separately for each. A fresh label uses the
uniform initial law. A release uses its full transition to the next
prescription. A root transition expands as above. Store each product by
the subset of heads and number of distinct fresh labels. Multiply by the
falling factorial of the fresh population at the end. The check first
recovers the original unexpanded sum exactly for each number of fresh
labels. Then each subset is compared to the product of the specified
excesses and the remaining basic charges. Each basic charge deducts
the labels unavailable through release and adds the sum of positive
release excesses, which overcounts if that release was already used.

All 9,600 comparisons pass (4 release lists × 6 shifts × 25 loads ×
16 subsets). Minimum relative room with a release is about 0.05784%.
The unexpanded assignment sum exceeds the product using only basic
charges in 594 of 600 cases. This tests the last-record rule and the
necessity of the excess terms on an actual family of site transitions.
The all-history injection, simultaneous site exclusions and run prices
for the full joint event remain open.
