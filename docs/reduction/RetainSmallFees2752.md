# Removing low-degree terminal charges

At load six the Walk bill gives a minimum front degree of two.
The [exact replay](RetainExactSix2752.md) uses it to skip high selected
counts. A [direct count](scripts/RetainSmallFees2752.py) of the union of the three terminal supports
gives 5001 states including the direct starts. Grouping by selection
and projecting to the tariff arguments leaves 15851 keys after pooling
the low word bits. Of these, 8627 have degree zero and 4373 have
degree one. The pruning below does not require pooling.

For a fixed front table and threshold M, check that both Boolean
branches vanish on (a,h) for h ≤ a < M. In a sparse term for degree
D < M, the outer guard requires a ≤ D and the inner sum uses
h ≤ a. Either the guard fails or the left factor vanishes. Thus all
three regions of the menu give zero for any rear table. Every summand
of the row numerator contains the menu as a factor. The rounded fee
is consequently zero because the positive denominator exceeds its
predecessor. This argument applies to the original table evaluator
before substituting the factored formula.

For M = 2 only three positions per Boolean branch are needed. A
check of those six entries can therefore replace
evaluation of the tariff at D = 0 or D = 1. If any check fails,
retain the original tariff for that front.

The pooled keys use 183 distinct fronts. The script checks each branch
of each such front using the row generator. For each branch 52 fronts
start at degree two, 75 at three, 46 at four and 10 at five. Thus the
uniform cutoff leaves 2851 keys. Testing each branch against its own
minimum leaves 1139 keys in each branch. These counts describe the
Python evaluator. The Lean shortcut uses a checked predicate at the
actual argument, so its validity does not depend on the support counts.

## Composing the checks

Use the low-degree evaluator below two and the factored tariff at all
other degrees. Each branch agrees with the same original tariff.
For any two lists representing the seventh start and the ordinary
output, evaluate the former at the unseen direct price and the latter
at the ordinary price. Multiply only the direct value by the multiplier
through stage six. The seventh-start identity replaces the first list
value by the initial sum. The forward invariant replaces the second
list value by the common sweep. Their combination is the common score,
so the final integer comparison can use this expression directly.

## Checking the sample cells in pieces

Both direct price samples reached the kernel memory limit at the table
calls. The samples at load six have s = p = y = 0. Their rank row at
j = 0 is zero except at word 15, whose value is 2^500. The plain front
uses d = 0, m = 1, r = 0, b = 6 and the grouped front uses r = 1,
b = 4. For both fronts the rear limit at word 15 is zero.

Cache a finite list of pairs (key, value) by comparing it to the same
list mapped to (key, original function at key). Equality implies
equality at every listed key by induction. Look up the first matching
key and fall back to the original function on a miss. Thus the
replacement agrees everywhere, including on unlisted keys. Separate
proofs for disjoint lists may be combined by concatenation. Project
the three functions of a table into this format independently.
The resulting table is equal to the original by function extensionality.

## Width 16 without pooling

[Raw support replay](scripts/RetainRawSupport62752.py) keeps the full
four-bit word m. It recovers the pooled selection after removing the
prefix and checks the front values agree for each of 250 fronts.
There are 4855 states and 5904 selected rows. The resulting tariff
support and table argument counts are as follows.

| Cutoff | Tariffs | Front entries | Rear entries | Rank entries |
|---|---:|---:|---:|---:|
| None | 18360 | 1741 | 4387 | 7280 |
| Two | 3091 | 1518 | 3328 | 2240 |
| Individual minimum | 1277 | 1180 | 3328 | 1840 |

These are scheduling estimates for the sparse formula. For a degree D
include all front indices h ≤ a ≤ D. For each nonzero rank word and
each allowed fresh count i, include all rear indices i ≤ e ≤ i+D
and j ≤ e. At this load these ranges stay in the short region. Count
all 16 words for each allowed rank index, including the zero ranks.
The table excludes the work of proving the cutoffs. In particular,
the two-branch check at degree two uses six entries per front before
deduplication. All unchecked lookups retain their original definition.
