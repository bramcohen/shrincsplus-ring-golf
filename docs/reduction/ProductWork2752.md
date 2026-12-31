# Product replay work and packed comparisons

## What the queue sample can establish

Run [ProductWork2752.py](scripts/ProductWork2752.py) with Python 3 and
`--queue capsplit3_costs.tsv MANIFEST.tsv SRC626` using the report and manifest
of P-20261230T032701-primary-capsplit3. The output SHA256 is
`b47106aa673983ee878a87ad5bedccdda6a8576eaa3c98665a4271d653635ba4`.
The script compares SHA256 of each Product source blob at
`6263f64d0bab010f015a326d050f72f4b62a9686` with the queue manifest.
It does not compare dependency closures.

Of 651 Product modules, 645 have identical source and all 645 succeeded.
They account for 116,840 of 125,184 serial seconds. The sample includes
one failure among the other six. Even assigning the six zero time, at
unchanged durations two slots need at least 58,420 seconds by summing
busy time. The matched portion alone needs a factor of 17.98 against
the proposed 6,500 serial seconds. FullLowShape4 and FullLowShape5
also exceed the 10 per-process target at 11.5 and 10.8 reported GB.
A new dependency cut or different reduction cost can change all these
figures. This is a comparison scenario, not a lower bound on a new build.

## Work per successful full scan

Use [CellCommon](../../src/Uniform2752FinalPProductCellCommon.lean),
genStates and supportedB. Exclude the specialized load 6. At cap
c = min(q,9), the five nonnegative state coordinates sum to at most c.
Slack gives binomial(c+5,5) tuples. For c = 9 remove the single k = 9
tuple. At j = 0 keep only positive k and four zeros, at 1 require
h = w = 0, at 2 require w = 0, at 3 and 11 keep all. At 4 through
10 keep w zero or maximal, counting coincident endpoints once.
Sum the first eleven counts for step, all twelve for well-formedness
and the last for guard. The script enumerates exactly these predicates.

| cap | cells | step per cell | well-formed per cell | guard per cell | guard groups per cell |
|---|---:|---:|---:|---:|---:|
| 7 | 1 | 5029 | 5821 | 792 | 330 |
| 8 | 1 | 7730 | 9017 | 1287 | 495 |
| 9 | 37 | 11405 | 13406 | 2001 | 714 |
| weighted total | 39 | 434744 | 510860 | 76116 | 27243 |

Count only the range loops of checkStepFast, checkWellFormedAt and
checkGuardAt. The total is 48 × 434744 + (48 + 72) × 510860 +
49 × 76116 = 85,900,596 comparisons. This excludes scalar tests,
term checks, bank construction, rank checks and any repeated reduction.

## Exact replacement for the two largest loops

For naturals let F(i,X) denote the i-th base 2^144 digit. Put
P(c,X) = sum over j < 24 of F(c+2j,X) times 2^(288j).
Compute this by shifting right 144c and masking with 24 copies of
2^144−1 spaced 288 bits apart. Disjoint binary intervals give the
formula, including when X has arbitrary higher bits.

Let D = 2^288, H = sum over j < 24 of 2^287 D^j. For A and B packed
from 24 digits each strictly below 2^287, all A digits are at most
their corresponding B digits iff ((B+H−A) AND H) = H.
Indeed the difference is exactly the sum with digits
2^287 + b_j − a_j, each between 1 and D−1. This proves absence of
borrow, carry and natural subtraction truncation. Its high bit is set
exactly when a_j ≤ b_j. The same argument works for any digit count
and stride with the sentinel in the top bit.

* For checkStepFast retain all scalar and term tests. For c = 0,1
  compare P(c,ap.2) with 2^68 P(4+c,tp.2). Each right digit is below
  2^212. The index shift follows from pairLane at positive indices.
* For checkWellFormedAt retain tp.1 < 2^144. First verify that the
  low four digits of X = tp.2 are copies of tp.1 and digits 52 through
  71 are copies of F(51,X). Each block is one masked equality against
  the value times the geometric sum of the appropriate length. The
  middle digits 4 through 51 compare to themselves by definition.
  This proves exactly the 72 equalities without constraining higher
  digits. Now compare P(4+c,X) with P(3+c,X) for c = 0,1. At c = j = 0
  the right digit is F(3,X) = tp.1 by the first block check. All other
  right digits are the preceding positive lanes. This proves both
  directions for the conjunction, even for malformed inputs.

## Sharing guard work

For fixed q and fee bank, guardNumWith and guardDen depend on
(k,x+y,h,w) alone by successive natural subtraction. Each such tuple
is attained by setting y = 0, and the same slack count in four
coordinates gives the last column. Across the 18 common loads at
widths 16 and 32 this falls to 14,391 groups if the fee banks agree.
Share only the numerators and denominator. Each state still requires
its own comparison against its own terminal pair.

For q ≤ 27, supported states have n = q−k−x−y−h ≥ w. The five
arrival weights sum to 79872^(n+h) by induction on the rate list.
Each step preserves length five and multiplies the sum by 79872
since every rate is at most 79872. Thus their sum is below 2^459.
Require a checked bound below 2^348 for every used fee, falling back
to the original test on failure. Keep lane zero scalar. For c < 6,
pack fees at r = 1+c+6j for j < 8 with stride 864, separately at each
k and arrival index t. Take the five-term weighted sum of these packed
words. Each resulting digit is below 2^807 by the sum bound.
On the right shift tp.2 by 144(4+c) bits to the right, mask eight
144-bit fields at stride 864 and multiply by guardDen. Each digit is
below 2^(144+204+459). Both sides therefore satisfy the sentinel
lemma with stride 864. The six tests and lane zero cover all 49 lanes
exactly. No equality of terminal pairs across states is assumed.

These transformations leave the original scalar obligations and bank
lookups in the specification. They require a Lean equivalence proof
and fresh queue timings. Fewer tests alone give no speed guarantee.

SRC626 is the src directory at 6263f64d0.
