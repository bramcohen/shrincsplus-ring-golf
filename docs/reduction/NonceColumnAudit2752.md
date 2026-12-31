# Column and row audit for the installed grid

Reviewed ReaderPoolLaw2752 §§9–10 at e45f27d39 and RowCharges2752
at 279e229b6. Both conditional reductions pass. This is a paper
audit. The scope matters when using them together.

## Whole column

For fixed halves and coin, let N(A,h) count live rows by mask and
physical table. Write h[z] for replacement on A. Applying stable
first with z and then with h gives
N(A,h) = N(A,h[z]), since h[z][h] = h. The bijection
(h,z) ↦ (h[z],z[h]) therefore preserves the weight N(A,h).
The imposed output becomes the first coordinate after this change,
leaving exactly card (Tables D) choices for the second. Each dead
row contributes the same factor at its own physical table. This
proves precisely Sampling.ColumnLaw.law after allRows. In particular
there is no factor counting masks at a dead row. Coin preservation
suffices for pulling this calculation back along the row equivalence.

For live_eq, on the mask both sides use the replacement. Off it,
SignLogInstalledGridGenuine2752 Ordinary.installed_read reduces
genuine addresses to Ordinary.answers. Salt extracts the high
message above bit 191, coefficients use the installed table, and
a genuine deep hit has seed kind by genuine_kind. Only its zero
second operand reads S. At a nongenuine deep hit outside FreeDeep
the kind is nonseed and the operands are the prescribed pair.
A gate hit after a deep miss must likewise be prescribed. Thus
ordinary agreement is needed only on prescribed or background
reads here. This checks the split including an unused nonzero
second operand at a genuine seed packet.

## Marginal

Condition on the primitive raw and coin tickets and source secret.
At every step where earlier data select a coordinate permutation,
each prescribed output block has exactly one input conditional on
that history. This includes the three key header classes if the
source uses distinguished key coordinates as in ReaderMixture §2.
Apply §10 step 1's rank permutation there too, in merge and repeat
order. If key requests are already physical, use identity there.
A literal identity on normalized key coordinates alone would only
justify the marginal, leaving source agreement to check.

The extraction of each seed word and independent dummy is a
bijection to (S, ordinary block). Conditional lift distributions
need only be normalized on labels having positive mass. Sum later
decorations out first. For owners the equality pattern of the two
lists of coordinates must agree for the permutation to exist.
For frames, raw_ev with a singleton indicator gives the same
uniform point mass for every decoder at each fixed start array,
provided the conditional selector and table draws have joined law.
The starts and highs then give one full uniform word per message,
independently of frames. Thus discarding r+s+m overwritten ordinary
positions leaves M^(−(d−r−s−m)) times M^(−s−m) for each compatible
table at fixed raw. This is M^(r−d), also the original count divided
by the size of the uniform table space. This argument needs the
specified full block experiment on all rows. It does not prove
stability of the selected mask or replay of a projected service.

## Charges on the same rows

A nonempty hit set contributes at least one to its cardinality,
including with repeated hits at different indices. Extending by
zero off usability therefore gives the pointwise indicator bounds.
For the budget sum stepCharge over positions, using nonnegative
payment at inactive positions. Replacing liveJ by Jx requires
equality on each usable column. Off usability the fee must still
be nonnegative. Preserve the same marker count M and star when
applying ReaderAllowance.inputs. At each unusable cell the residual
is 3115008 / 119808 times 2^40 = 26 times 2^40. Both half indices
range independently, so multiply by 2^256 per discarded row and
sum its mass once. Cancellation of the positive 119808 in hk
and monotonicity with the nonnegative coefficient in hi give the
advertised launch bound. The aggregate hit estimates, hi and hk
still have to hold on that very population. The whole-column
marginal alone gives no equality after conditioning on usability.
