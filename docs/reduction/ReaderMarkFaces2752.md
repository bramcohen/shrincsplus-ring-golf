# Compute marked mixed differences by filling four faces

W19.45 replaces the construction of quickDiff b id at the
marked query points of 315d20a4c. The absolute values fit
in 11 bits. Their signs are determined by the coordinates.
The algorithm fills one boundary face at a time, starting
from a histogram with no boundary points. It does not need
a table of all the intervening prefix counts to compute
the differences. The mark factors still need cnt.

## Formula in Alias29.FastRows

Set n=cap b+1 and S=n+1. Use point index
I(t)=∑_{j<4} t_j S^j and field radix R=2^11. Initialize z
to the sum of R^I(d) over alphabet entries with digit vector
d, with multiplicity. Every d_j<n. Apply the following step
in increasing order j=0,1,2,3.

```lean
def fillFace (n j z : ℕ) : ℕ :=
  let s := n+1
  let w := 11*s^j
  let full := (1 <<< (11*s^4)) - 1
  let reps := full / ((1 <<< (w*s)) - 1)
  let face := (reps * ((1 <<< w) - 1)) <<< (w*n)
  let additions := acc (fun h => z <<< (w*(h+1))) n
  z + (additions &&& face)
```

## Invariant and carry proof

After j axes, the word counts the points obtained from each d
by independently replacing any subset of its first j digits
by n. For a fixed d these points are distinct, so every field
is bounded by the alphabet size r≤2025. At the next axis
the face t_j=n is empty.

A shift by w h advances the field index by h S^j. In the sum
of shifts, the coefficient of a field with index a is the
sum of the old coefficients at nonnegative indices a−h S^j
for h=1,…,n. This is bounded by r **even outside the desired
face**. All these source indices have the same remainder
modulo S^j. For each alphabet entry that remainder determines
which of its first j coordinates were replaced, because
each original digit is strictly below n. Hence at most one
of its current copies is a possible source. That copy can
hit a fixed a for at most one h. Summing over the alphabet
proves the bound, including shifts across the ends of blocks.
This is why the order of processing is specified. Thus no
carry from a discarded field can corrupt a retained field.

The quotient reps is the geometric sum with step w S bits.
The mask selects the last w bits of every w S block. For
a selected destination, subtracting h S^j only changes
digit j from n to n−h. As h ranges from 1 through n these
are exactly the possible original digits. Adding the masked
word therefore supplies precisely the missing copies with
digit j replaced and preserves all previous fields. This
proves the induction, with the unaltered histogram as base.

## Signed result

For each t read the final field at I(t). Negate its integer
cast exactly when an odd number of coordinates of t equal n.
Indeed by the signed corner calculation in ReaderMarkSparse2752,
each entry contributes the product of four differences
[t_i=n]−[t_i=d_i]. It is nonzero exactly at those copies.
All copies at the same t have the same sign, because the
number of unreplaced coordinates has the same parity as
the number replaced. Hence this signed read equals quickDiff
b id pointwise. Substitute under the four totals of markValue,
or use it to justify the signed table of W19.36. This proof
is specific to id. Applying it after the nonlinear multi
transform would lose terms.

## Pilot and price

Run scripts/ReaderMarkFaces2752.py. The pilot checks the
entire integer after each face against explicit copies and
compares the final signed fields against direct successive
differences of prefix counts. All 20657 fields match, with
5499 nonzero and 3576 negative. The final bit lengths for
second, middle and last are 45053, 110000 and 72171.
The ordered signed transcript SHA256 is
9815880bd7f7c17adb6f59fa4490fed3923595f274777848c8f16f7660df6041.

The three grids require 12 face steps containing 96 shifts
of whole words after histogram construction. Allow +11500 B
for the construction, correctness proof and use, 0 μG and
zero CPU credit until measured. Risk is high if intermediate
words persist or are reconstructed per lookup. This is an
alternative to verifying W19.36 by a scan of the original
differences. Do not count that scan as a further saving if
it has already been removed. W19.43 serves the different
purpose of reading cnt for the mark factors.
