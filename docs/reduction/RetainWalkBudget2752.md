# One integer budget per load at 2,752

After the forward pass, keep the initial charge and the final population in
the same units. For load q and width i let m(i) bound the sum of the
position-zero numerator and the generation-seven terminal numerator.
Both denominators are U = 2^192 rowUnit(gridUnit,q), since the initial
deck is at index seven and the last roll has zero steps remaining.

Factoring the position counts and unit caps gives a common rational a/d
times c(i), where

    a = 13259844660446897677660399132889935970306396484375
    d = 4233566932182983561830534051091732347198977301038435044941933865368420008067072
    c = (223142400, 86906880, 2649600).

This includes the micro-unit conversion and the 2^200 pool denominator.
Checking a c(i) pooled(i,q) / d against the exact fractions in
Uniform2754WorkerThreeSixInputs.weight gave equality for all 69 pairs
with q from 6 through 28. The conversion introduces no rounding loss.

Prove the constant identity by three closed comparisons. Substitute it
into the forward subtotal bound, combine the two terminal numerators
and use monotonicity in each m(i). Clearing the positive denominators
leaves the sufficient condition for T ticks

    10^9 sum_i a c(i) pooled(i,q) m(i) <= T d U.

Only this final comparison needs a tick budget. It permits sharing the
fractional parts between widths and does not assume particular cutoffs.
