# Univariate middle degrees

## Approach

For the degrees from six through ten after including the center,
use the same spacing for the two incoming values as in
[the paired sum](LateDirectTwin.md). Read the univariate coefficient
at a power of two. Only one arrival variable remains in this sum.

## Estimate

There are at most five eligible degrees. The envelope used for the
detailed contribution also bounds this part, since it uses at most
one term per degree. The sum of the two envelopes fits with more
than 2,500 bits to spare in the 8,192-bit spacing.

## Proof

The univariate expansion of a lifted list has nonnegative coefficients
and degree bounded by the list length. Evaluation at one bounds every
coefficient. The existing radix exceeds this evaluation, since it
comes from evaluation at (1,1) before setting the second variable to
zero. For a symmetric list this is the univariate evaluation at two.
Require the new radix to exceed the evaluation at one as well. Digit
extraction in both radices then yields the same coefficient. Multiplying
each paired term by its coefficient and degree weights preserves its
two inequalities. Degrees outside the middle range contribute zero.
