# Common free rates after the second selection

Keep the [two-step width expression](RetainWidthProduct2752.md) exact
and apply common rates only to free activations from step three.
The [pair comparison](RetainPairEnvelope2752.md) preserves the
width-specific rates. This note describes the next inequality.

At width u in {16,32,64}, the successive common upper rates are
31/30, 481/480, 1 and 1. The first two equal
1+1/(2·15) and 1+1/(32·15), respectively. The installed formulas
use u−1 instead of 15. Hence each comparison holds even at the
smallest width, where equality is required. This keeps the same
trial operand as the refined grouped estimate.

For a proof by induction compare continuations X and Y by the
two assertions X≤Y and 0≤Y on reachable states. Multiplication
by a shared nonnegative factor and addition preserve both.
On a free choice of e from F positions, first replace X by Y at
the old weight. Then increase the rate r to R. The coefficient
choose(F,e) r^e increases because 0≤r≤R. This second step only
requires the sign of Y. The four marked and ordinary binomial
factors are common. The account charges are nonnegative for
reachable transitions. At a forbidden true flag the charge is
zero and the next state need not be sound. The initial state in
the root mixture is sound for every index in the summation range.

The terminal comparison can be supplied separately. In particular
the exact pair continuation is nonnegative because the individual
responses, charge peaks and choice coefficients are nonnegative.
No rounding of the root or first intermediate distribution is used.
