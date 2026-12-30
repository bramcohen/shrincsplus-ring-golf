# Directed backward calculation at 2,752

## Approach

Use the two endpoints from [the interval rows](RetainedIntervals2752.md)
in separate positive recurrences. Round each continuation once per
block to a multiple of 2^−200 in the same direction. Start with the
[terminal prices](RetainedGuardCounts2752.md). Pack the 16 mask
values in order, multiply by the mask prices packed in reverse order
and take digit 15. The two possible outgoing flags have disjoint price
masks. Apply this procedure after summing over successor counts, so
that the reverse price polynomial is multiplied only once per flag
and type of transition. All continuation vectors are computed.

## Estimate

The ordinary step divides by 2^672, from 320 bits for the law and
352 bits for four slot prices. The modified step divides by 2^903,
using 231 additional bits for the front mass. Block prices at most
120 and at most 14 additional arrivals imply a bound of 2^322 on
each summed law entry. This leaves room for a conservative 15 bits
of continuation growth per step. The proposed digit width is 1280.
For the pair with previous cap 20, current cap 33, j = 2 and false
triple flag the direct calculation needs 27 distinct layers in the upper
direction and 29 in the lower direction. In a Python check the largest
sum of the unaligned coefficient bounds across all steps and
both directions had 1,026 bits.

## Proof

For n digits, multiplying the series of f by the reversed series of g
gives coefficient k equal to the sum of f(i)g(j) over i+n−1−j = k.
The central coefficient k = n−1 is their dot product. Every coefficient
is bounded by the product of the sums of the entries. Both statements
persist under summation over a common index set. A strict bound below
the radix on every coefficient makes division and remainder exact.

For each of at most 32 successor counts the directed law entry is
at most twice the sum of the common mask caps times their falling
factorials. The bound on each falling factorial by 120^m gives

    2 · ∑_{0 ≤ m < 15} 120^m ceil(4^m · 2^320 / (4096^m m!)) < 2^322.

A slot price is at most 2^88. For a marked slot erase its price by
substituting 2^88. The sum of all free masses is at most 2^231 by
front conservation, so combining the free terms also gives a price
at most 2^(352+231). The same bound holds for each forced term,
the normal term and the term continuing a later change. There are
at most seven such terms, each with at most two outgoing flags.
The ordinary step has only two flag terms priced at most 2^352.

Suppose t blocks have been processed, with 0 ≤ t ≤ 10. Each successor
value is at most V = 2^(200+15t). For a common bound put s = 0 or
231 for the ordinary or modified step. Allow 16 terms, 16 masks,
32 counts and a factor of 16 for misalignment. Each coefficient is
bounded by

    2^(4+4+5+322+352+s+4) V ≤ 2^1272 < 2^1280.

The central coefficient needs no misalignment factor. Division by
2^(672+s) gives at most 2^15 V, an integer upper bound preserved by
both floor and ceiling. The terminal bound starts the induction. The
final 34 initial weights sum to 32^29, so even the product of the
two sums for that last extraction is at most 34 · 2^365 · 2^145.

## States and active terms

Use a pair of functions on flags at each boundary. At boundary
11 the first function is the rounded terminal vector and the
second is zero. Starting after the first marked block, the first
function represents the value with no changes. The second represents
the value with exactly one change. A block passes the second
function through its ordinary transition and adds the modified
transition of the first. The ordinary transition of the first
function supplies the next ordinary value. At the head, add the
normal mass times this last ordinary transition to the changed
numerator before rounding. This implements the sum in
`SweepMatrix.exactPrefix` with the same placement of the mass.
Earlier blocks carry only the combined first function through
ordinary transitions.

A flag f and mask D select next flag (2f+d) mod 8. Here d is one
exactly when D meets a slot strictly after the date and at most 35.
If the date is in this block the corresponding slot must also be in
D. Put zero in the price field of any disallowed mask and of any
mask selecting the other flag. The two choices of d give distinct
flags since their residues differ by one modulo eight. This permits
two terms per type of transition and makes the calculation valid for
all eight current flags without a reachability hypothesis. A zero
price polynomial gives a zero contribution without evaluating the
successor. Each old carry is below 34 at block zero, 19 at block one
and 13 thereafter, matching the clipped endpoints.

At the head and in the tail the possible changes consist of the
single free-price polynomial, up to four forced-slot polynomials,
the ordinary polynomial continuing a later change, and the ordinary
polynomial weighted by the normal mass at the head only. Multiplying
the continuing polynomial by 2^231 places it on the common scale.
If all changes after a given point have zero mass then the second
vector there is exactly zero, since directed rounding fixes zero.
The prefix required before the head has length (j+1) div 4.

## Matching the rational row

The target is `FirstRow.directedCost`. At a terminal round the guard
using `SweepMatrix.fine`, and apply that same rounding to the sum
at each block. An upper comparison x ≤ v/2^200 for an integer v
implies ceil(x·2^200) ≤ v. The lower comparison gives the analogous
floor inequality. Consequently an integer bound for an unrounded
step on this grid also bounds the corresponding rounded step.

For a list of marked blocks count the number of blocks strictly
after the head. A suffix with at most this length uses the two
components of `refinedValue` on `flagged` blocks. The first component
represents a change already used and the second a change still
required. At the head, `injectNormal` contributes the normal mass
times the plain transition to the special transition. The remaining
prefix is exactly `frontValue` on the plain layers. Thus the first
component at the start is `roundPrefix`. The initial flag has value
zero, so all other flags have zero initial mass. Multiply the central
digit comparison by the binomial weights, divide by 32^29 and take
the upper minus the lower, omitting the lower at the first endpoint.

## Reproduction

Run the packed check from the repository root.

```sh
python3 -I -B docs/reduction/scripts/RetainedBackward2752.py --all
```

This reads the grouped law and tariff fields, computes the seven
mass terms and all successor vectors, and compares each direction
with the reference replay. Omit `--all` for the two cases with
(e,j,b) equal to (33,2,0) and (1,35,1). They include both the
largest timing case and the last possible date with no lower term.

## Scalar certificates

`Uniform2752RetainedArithmetic` computes a packed state for each
of the two change flags and eight history flags. At every boundary
`canonical` selects the same state by a literal flag index. This
lets the kernel reuse the suffix when two histories reach the same
state. The law selector and the price group use the same device.
The dot product skips the layer calculation at zero successor digits.

`Raw.sharedQuote_eq` in `Uniform2752RetainedRankPacking` proves that
these choices preserve the integer quote. In particular the zero
digit contributes a product with zero, and each branch of the two
selectors uses the original table and price group. Applying the
identity to both directions gives the hypothesis of `Raw.bracket`
once their integer difference is bounded. The terminal values,
mask payments, layers and successor vectors are computed from the
input fields in each reduction.

The three generator modes can be run from the repository root.

```sh
python3 -I -B docs/reduction/scripts/RetainedTariff2752.py --lean
python3 -I -B docs/reduction/scripts/RetainedTariff2752.py --directions
python3 -I -B docs/reduction/scripts/RetainedTariff2752.py --checks
```

The first output gives the tariff literals in
`Uniform2752RetainedArithmeticData`. The second gives the scalar
equalities in `Uniform2752RetainedArithmetic01` through
`Uniform2752RetainedArithmetic18`, in that order. Each module checks
34 pairs and imports the preceding module. The two modules for each
endpoint give 68 pairs, with a separate kernel proof for each
direction. Importing `Uniform2752RetainedArithmetic` brings in all
1,224 equalities. For the first endpoint the lower
scalar is zero by definition. The other 544 lower checks use the
predecessor from the ordered endpoint set. The third output is the
case split in `Uniform2752RetainedConcrete`. It checks the predecessor,
tariff bounds and signed budget for each of the 612 supported pairs.
`Clipped.price_bound` then applies the bracket to the row admitted
by the retained count restriction. The physical cap and the word
coverage premises remain explicit in `Recorded.early_quote` and
`Recorded.middle_quote`.

## Parameters at load 29

The wave cap is `Wave.cap29`. Use the two encodings `u` and `d`
from `Sieve.Small.FirstBooks.Q29` in `Uniform2752LargeFirstBook29`.
They come from the same `book(29)` as the price calculation.
`Wave.valid29` checks the cap. The table of scans in the book
satisfies `Wave.Cyclic.good` by `Q29.scans_ok`, so applying
`Wave.Cyclic.witnessed` proves the required cyclic book condition.
No extra bound on the derived coverage list is needed for this step.

Use `Uniform2752InteriorBandTariffCheck.TK` for the tariff constants.
Its six fields are the weight 2^80, the unit 65536, the value 2048,
the common multiple 6783000, the shape [1, 2, 4, 8, 17, 42, 76, 250]
and the groups [0, 0, 0, 0, 1, 1, 2, 3]. The weight is positive.
Substituting these parameters in the quote leaves the choice of
rate and the word completeness and physical cap conditions.
