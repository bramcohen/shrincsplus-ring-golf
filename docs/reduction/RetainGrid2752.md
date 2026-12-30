# A 512-bit digit for the grouped retain bound

**Statement.** At 2,752 use B of [RetainGrouped](RetainGrouped2752.md)
with the upward grids below. The result still dominates the original
joint price. Once the four integer operands meet their size checks,
one ordinary natural product per triple, addition and extraction
in base 2^512 give the exact final contraction. The numerical inputs
here come from directed rounding. They are upper estimates under
[the same assumptions](RetainDelta2752.md#input-identification-and-rounding),
not formally verified source comparisons.

## Producing the operands

At shift e store ceil(2^e x) for a nonnegative rational x. The value
represented is this integer times 2^(−e), also when e is negative.
Round a sum at its output except where indicated below. All later
uses are monotone on the nonnegative inputs. In particular, apply
rounding **after** a signed difference has been converted into lane
charges. Use the original menu rounding before touching any fee.

* Keep the root charges at 2^500 and the width weights as given.
  For each nonroot book use shift 32+8n for n activations, separately
  for the two flags. For the last book n=b and the pulse is summed
  before rounding. The last book has no flag split.
* In steps one through six use shift 32 at each output state. Pool
  widths before the first rounding. To form a step with lane
  activation count n, multiply the stored input by its integer
  activation coefficient and lane and by 2^(8(25−n)).
  For a free rate a/r the activation coefficient uses r^q times
  the rational polynomial coefficient, an integer since there are
  at most q positions. Divide the sum upward by r^q times 2^232.
  Indeed the input and output factors 2^32 cancel, leaving the
  aligned lane denominator 2^(32+8·25). For step one replace this
  rule by the exact root expression. Clear 64^q, 2^500 and the
  common denominator of the weights as in RetainGrouped, align
  the lane denominator to 2^232 and multiply by 2^32 before the
  ceiling. The root cancellation uses n≤q−lit.
* Compute T(z), G and the first lane blend of RetainGrouped by
  integer products. Use shift 32 on U after the n sum, also for
  the coarse lane summed over first masks. The same 2^232 divisor
  works here because the three-pick coefficients are integers.
  The last lane max gives D at shift 32+8b. Index c=6 refers to
  the single pulse. Do not round a second time while adding masks.
* For the terminal price at c,i use shift 74−8i. For the fee at
  s,p,y use shift 64+8y+5s+2p after the overlap sum, including
  p!/2048^p. This applies equally to the fee from the coarse
  coefficient maxima. Use the unmodified high-region decision
  on each term.

The integer tests for the final contraction are as follows. Check
them at generation, with the bit bound w meaning 0≤x<2^w.

| Operand | Stored integer | Bits |
|---|---|---:|
| Left weight, including the sum in the coarse case | u_l | 111 |
| Last lane for **one** second mask | d_c | 33 |
| Terminal price | t_ci | 75 |
| Fee | f_sy | 94 |

These are explicit input checks. They need no assumption about
the number of leading zero bits of an uncomputed coefficient.
If a width check fails the proposed certificate does not apply.

## Integer polynomials

Fix K,j,d,b as in RetainGrouped. Write a=K−j, p=d−b, L=q−K−d,
h=j+b. Then L+h+a=q−p. Put

    C = 8+X,    M = 8+4X,    H = 8+8X.

Use the three polynomials

    U = ∑_l u_l C^(L−l) M^l
    D = ∑_c d_c 8^c H^(h−c) ∑_{i=0}^{q−c} t_ci X^(q−i)
    F = ∑_{s=0}^a a↓s 4^(a−s) M^(a−s) ∑_{y=0}^{s+p} f_sy X^y.

In the coarse lane sum D over v. Otherwise use that mask's D
and its own F. For each fixed K,j,d,b sum U D F over the lanes
and take coefficient q. Multiply it by choose(d,b) and divide
by 2^e where

    e = 202 + 8b + 2a + 3q − p.

To see this, a contribution to degree q uses i−y shifts, since
the initial degree is q−i+y. Write each shift factor as
8(1+wX/8) with w in {1,4,8}. There are L+h+a−c−s factors.
With the extra 8^c and 4^(a−s) the power of two from the
unshifted factors is 3(L+h+a)+2a−5s. The power from the four
operand grids is

    32 + (32+8b) + (74−8i) + (64+8y+5s+2p).

After division by 2^e the net scaling including the shifts is
2^(−11(i−y)), as required. The pulse has only i=0. Since
0≤e≤202+11q≤510, a single denominator 2^512 suffices for
the complete load sum by shifting each extracted contribution
left by 512−e. This denominator is independent of the radix.

## Digit bound

All coefficients are nonnegative. Evaluate the coefficient sums
at X=1. With at most 29 terms in the l or i sum,

    U(1) < 2^116 · 16^L
    ∑_v D_v(1) < 2^120 · 16^h.

The second exponent is 4+3+33+5+75, counting masks, outputs,
lane width, indices and terminal width. Here 8^c 16^(h−c)≤16^h.
For the fee, consecutive scale factors a↓s 48^(a−s) have ratio
(a−s)/48≤28/48. Their sum is less than 4·48^a. Therefore

    F(1) < 2^(94+5+2) · 64^a.

Use at most 15 first masks. The sum of all products has
coefficient sum strictly less than

    2^(116+120+101+4+4(L+h+a)+2a) ≤ 2^509.

These same estimates bound each intermediate partial product
separately, even when a later factor vanishes. Evaluation at X=2^512
therefore has no carries. A reduction modulo X^(q+1) after any
partial sum or product is valid because degrees only increase.
The multiplicity choose(d,b) is applied **after** extraction.

## Check order and working set

Stream by load. Form the root and five subsequent distributions
in two alternating buffers. Reduce the last distribution first to
the coefficients of T(z) by k,i,f, then to G(K,n,d,l).
Release the state buffers. Generate the terminal bases
8^c H^(h−c) times the reversed price words once per h,c and
the last lanes D once per h,b. For each K, form only its fees
and for each j keep only the current blended left weights and
F words. A fine rear mask needs h≤5, so its isolated keys are
exactly h for v=4,8. For the other masks use the ordinary key.
The coarse fee uses the maxima from all reachable keys before
forming its overlap polynomial. Those maxima are taken at fixed
K for the front, including in the tail. Do not take a maximum
over unrelated first counts.

Across the 26 loads there are 237,294 extractions. This is the
sum of min(d,25)+1 over q,K,j,d. Of these 21,966 have K<5
and j+b<6. Summing the D F products over second masks before
multiplication by U therefore takes at most 5,487,168 first
products and 544,818 second products. This count still includes
zeros. It excludes the construction of the operands. No proof
of a kernel resource gate follows from it.

For the final check one can use per-load caps in millionths.
If m(q) is the upward cap on the extracted integer numerator
times 10^6 divided by 2^512, require

    1000 ∑_q m(q) + 103713903664 ≤ 1134 · 10^9.

These caps replace the original N(q) in the final comparison,
not in the source definition of zRow. Keep the 0.123 fee outside
and use the natural terminal comparisons separately.

## Reproduction

Prepare the [same five books, last book, menus and table](RetainDelta2752.md#reproduction).
Run from the repository root with a shell that supports pipefail.

    set -o pipefail
    S=docs/reduction/scripts
    c++ -std=c++17 -O3 -ffp-model=strict -ffp-contract=off "$S/RetainGrouped2752.cpp" -o "$B/emit"
    "$B/emit" "$B" --grid | python3 -I -B "$S/RetainGrid2752.py"

The [emitter](scripts/RetainGrouped2752.cpp) uses directed binary64
operations and then upward grid rounding. Monotonicity means an
upper operand rounded again can only increase the bound. The
[reader](scripts/RetainGrid2752.py) checks indices, lengths and bit
limits, rebuilds the polynomials from decimal integers, and checks
the exact price against the directed scalar calculation for each
load. It does not trust the latter for the final contraction.
The stream is scratch data. Its approximately 397 MiB need not
be stored or included in a submission. A source proof must still
supply bounds on the emitted operands from the original books,
menus, moments and state recurrence.

## Numerical estimate

On all 26 loads the exact contraction of the emitted operands
passed the four size checks and the directed scalar comparisons.
The sum of the individual ceilings was **1,029,945,644 millionths**.
At q=18 the directed scalar ceiling is 80,195,726 and the
integer contraction gives 80,195,725. The other ceilings agree.
Thus the trial gives **1133.659547664 µG** before the fee and
**1133.782547664 µG** including it, leaving 0.340452336 µG
in the pre-fee booking. A Python replay from saved operands
took 161.32 user seconds. That measurement excludes generating
the operands and does not project Lean time.
