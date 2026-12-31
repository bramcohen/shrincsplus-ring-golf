# Numeric signing sheet port

The source is Uniform2752SignSheet15 at f2a8c055ff. The split keeps
its fixed-point power proof and its fifteen millionth quotes on main.
The existing capped-log price flow on w12-cap-rate at d4afffb0a owns
the real-valued Sheet interface and its live-bound proof.

## Core

Use HonestCostTransfer for the contest block rate and signing budget.
At scale S = 2^256, ceilScaled represents a rational input from above.
For nonnegative rational values below a/S and b/S, mulCeil a b divided
by S bounds their product. Apply this first to the squared base and
then at each bit of powerLoop. At an odd bit multiply the accumulator
by the base, and in both cases square the base for the next bit. The
remaining exponent is divided by two. The termination bound is
n < 2^33 and the resulting theorem is pow_le_powerQ.

The kernel comparison of the upward power of the reciprocal gives
2^16 < rate15^3744996. The contest block rate to the same power
equals 2^16, and both bases are positive. Monotonicity of natural
powers gives blockRate_lt_rate15. Apply pow_le_powerQ once again to
get blockRate_pow_le_priceQ. Keep quotes15 from the 154-block terminal
case verbatim. This core does not need the screen census.

## Sheet adapter

The source's stage prices use Uniform2752ScreenCensus for the screened
counts and multipliers. Keep the rational stage and per-level arithmetic
needed by checkLevels. Compute its fifteen inequalities with
decide +kernel. For each level, List.all yields its individual inequality.
Cast that inequality to the real numbers to fill the step field of
Alias29.U2752.LogCap.Price.Sheet. Cast the nonnegative gains and the
initial quote bound to fill the other proof fields. This instantiates
the existing Sheet without duplicating its declaration, Trace, or
comparison lemmas. The terminal bound uses the value at level zero and
395261 contest blocks. The owner and scan premises remain in the
existing flow and must be discharged there.
