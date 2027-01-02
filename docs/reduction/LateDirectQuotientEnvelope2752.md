# RP-2. Exact quotient inequalities for shaped LateDirect pages

## One row with both installed roundings

Fix n, the block b, and a fine or pooled state.
Write M = unitSize n and D = Packed.scale u b n 1.
Both are strictly positive at the installed widths.
Use the width chosen by sharedWidth for the
envelope row. Let I be a natural upper invoice at
that state. Let C be the nonnegative continuation
numerator after rewriting low and high as positive
sums. In the terminal branch take C = 0 and
D = 1, since advance omits the continuation.

The existing row advance is
M · ceil((I + 12 + ceil(C / D)) / M).
Suppose the next page is stored in units of M.
By linearity of the positive sums,
C = M · L, where L is the sum of the exact
integer coefficients times the next-page ticks.
For any proposed natural tick q the row bound
is equivalent to

    ceil(D · (I + 12) / M) + L ≤ D · q.

To prove the equivalence, cancel the positive M
in the output comparison. Use
ceil(x/d) ≤ z if and only if x ≤ d·z
for natural x and z and positive d.
The remaining test is
I + 12 + ceil(C/D) ≤ Mq, which is equivalent to
D(I+12)+C ≤ DMq. For the converse the latter
implies I+12 ≤ Mq since C ≥ 0. The intermediate
integer bound Mq − I − 12 therefore exists and
one can apply the ceiling equivalence again.
Substitute C = M L and apply the outer ceiling
equivalence after dividing by M. This proves
both directions, including at C = 0.

The formula permits arbitrary upper invoices.
For a packed bill I = Mj, the constant on the
left is Dj + ceil(12D/M). The second part is
computed once for the chosen block and width.
If a positive integer g divides D and every
coefficient of L, the constant can be rounded up
after division by g and all remaining terms
divided exactly. This follows from the same
ceiling equivalence. These changes introduce
zero rounding surplus relative to the original
row comparison. They remove the factor 2^913
from each q=28 continuation operand, not only
from the final page value.

## Coverage, grouping, and kernel budget

Use the closed family in LateShapedUpperCertificate2752
and its reverse page induction. Establish coverage
of the exact branch terms before dropping zero
coefficients. In particular, first rewrite high
with Larger.poolRowsEq and the positive fallback
sum. Separate upper bounds on the two prefixes of
the original natural subtraction do not justify
an upper bound on their difference.

For low, hold a source row and d = e+l fixed.
Its successor lookup uses j = k+d via next and
has no further dependence on e. Interchange the
finite sums and combine the coefficients over e
into the weights of each (d,o,a,s). This is exact
distributivity over the natural numbers. A shared
weight cache must be tied to the rate list, input
bit, block/width and k, plus d and the change of
channel. Equal successor positions alone do not
justify sharing their coefficients.

For the non-opening blocks, k+d ≤ 10 bounds d
to at most eleven values. Each has at most 11
successor indices, three channel tags and two
bits. The loose ceiling after grouping is thus
726 low value products per fine row. Before
grouping there are up to 66 (e,l) pairs and 66
successor/channel choices, or 4,356 products.
The opening requires a separate bound and has
only n+1 rows per width. All high contributions
can be shared at (i,k,c) within the same page,
since c is either zero or cut b n k. That gives
at most 4(n+1) high sums per page. These are
operation bounds, not kernel timings. Even the
loose grouped product count at 159,333 slots is
115,675,758 before sharing, pruning, or caching.
Naive rational evaluation has no plausible
kernel budget on that count. A control needs
the number of positive grouped coefficients,
maximum integer width, and peak memory as well
as the number of page slots.

## Replacement boundary and overlap

The existing output boundary is Six.verified,
which bounds acrossDates direct at the
unchanged directFee numerator for n ≥ 7.
Six.weighted also needs the separate n ≤ 6
provider. Aim the replacement at the verified
boundary after the new page induction and exact
root sum. Keep the binomial weights, installed
numerator, width agreement and invoice proof.
A certificate that still calls from_loads for
these same n retains the old loads. A witness
that merely provides SharedUpper cannot enter
from_loads, which expects the old tape's Cell
and numeric witness. Reuse or factor the
deterministic bridge to direct_high.

The existing post-RS-08 1,967,958 raw exclusive
bytes attributed to LateDirectChecked are a
gross ceiling for that cut before adding the new
checker and its inputs. The measured terminal
pilot saving is included if this larger cut
removes its frames. Installed shared rate and
invoice data must be priced as retained unless
all their other callers are replaced. The four
LateWeighted price files total 380,105 raw bytes.
The existing checked moment cache stays under
the terminal-choice strategy and cannot count
toward that saving. Its already measured
bank-zero packed slice saves 75,336 bytes.
Neither number prices the separate
Uniform2754ChainLateProofDpSharedRows route.

InteriorBandSieve cannot contribute its old bins
to this budget while RetainedFront consumes them.
The stronger joint intermediate bound can only
buy headroom if the integrated provider stays in
the closure and all its current input premises
are met. Any such headroom is a common budget
for the low and late variants. This exact
quotient route spends no headroom. A flat
interval alternative needs its own proof of
embedding every interior term into the upper
recurrence at the chosen endpoints. The endpoint
comparison alone does not certify the
normalized rates, invoices, or root weights.
