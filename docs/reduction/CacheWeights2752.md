# One integer evaluator for both sorts of cache proposals

The marked leaves can also be computed from the existing grid.
Use the CacheSlices2752 interface and keep all independent comparisons
with signed Query.compute. This replaces the old batch helper and the
marked streams only if both are absent from the chosen closure.

## Signed table

For b let n = cap b + 2 and let T be the four-dimensional prefix
counts of shifted alphabet digits as in CacheBatch2752. Thus T(i)
is cnt on the box [0,n)⁴, with zeros on its lower faces. For a marked
query take f = id. For an unmarked query take f = multi b. Extend
f(T(i)) by zero outside the box. Along each axis subtract the next
higher value from the current one. Scan in increasing flat index,
so the next higher value is still from the previous pass. At the
last coordinate on that axis subtract zero. After r passes each
entry is the alternating sum over the 2^r upper corners in those
axes, with sign given by parity of the offset sum. This follows by
splitting the corners according to the last new offset. At r = 4
this gives quickDiff for exactly the chosen f, including upper faces.

## Formula words

Encode each nonzero summand in central, front, back, markC, markA,
markB as a positive 12-bit digit. For the corresponding cnt call
let M be the four-bit mask replacing selected coordinates by n−1.
Take t = 0 for an unconditional term, or t = 1 through 4 for the
test that coordinate t−1 is at least n−1. For coefficient 2^r and
power v^e put

    digit = 1 + M + 16t + 128(r + 8e).

Here M < 16, t ≤ 4, r ≤ 5 and e ≤ 1, so 0 < digit < 4096. Use
least significant digit first, omitting zero coefficients. The
following are the intended interfaces in CacheSliceWeights2752.

```lean
theorem split_term (x tail : Nat) (h : x < 4096) :
    (x + 4096*tail) % 4096 = x ∧ (x + 4096*tail) / 4096 = tail
def batch (prefix : Nat) (forms : Nat × Nat × Nat)
    (args : List (Nat × Nat × Nat)) : List Nat
```

For split_term use Euclidean division and the bound on x. Removing
one from the recovered digit leaves fields of widths four, three,
three and one. Successive shifts and remainders recover the inputs.
The condition test is equality with n−1 on this box. Use the masked
coordinates to look up T. A left shift by r + 136e on marked inputs
or r + 1632e on unmarked inputs multiplies by the required factor.
Induct on the remaining digits to get exactly the original sum.
All 65 formulas have at most eleven digits. A zero word denotes the
empty sum. Repeated terms stay repeated.

For prefix i div 343 recover b by division by 25 modulo 11 and the
mark by comparison with 275. Supply the three formula words for
that prefix. Every argument uses the same signed table and three
weights. At each live point add the signed difference times the
product of the three powers to the argument's running total. Skipping
a zero difference is exact, including at zero exponents. Convert the
final sum to Nat only for the candidate. An incorrect clipped value
must still fail its independent signed equality. The resulting 28
ordered groups cover exactly the original index sequence.

Run python3 -I -B docs/reduction/scripts/CacheWeights2752.py. The
script parses the individual cnt terms from cee444f0a without executing
them, computes both cases and checks all 978 signed values against
the corresponding original literal. It does not use a marked-value
stream. The Lean kernel comparison is still necessary.
