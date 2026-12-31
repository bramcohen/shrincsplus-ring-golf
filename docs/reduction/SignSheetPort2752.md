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

## Legacy price table audit

The capped moment average at d4afffb0a and the Sheet adapter at
c5996a51b have no source import path to Alias29Signing. This remains
true when available recovered sources are followed. The price core
also has no path to the table. The old table is 5,663 bytes and
already excluded from the source budget.

The legacy path uses Alias29Powers as the table's sole direct
importer. Its four direct consumers divide as follows.

| Consumer | Role |
|---|---|
| Alias29Retry | Uses row_le 0, rate_le, and the 26-level continuation table with its slopes, level checks, and moment bound. |
| Alias29SearchRates | Uses the real rate and independently checked rational intervals for the signing and key-generation rates. |
| Uniform2754Calls | Uses the real rate and grid on its own row witnesses. The Calls descendants also use rate_le and their own grid witnesses. |
| Uniform2754ChainServiceNewCap | Uses rate and rate_pow for a 160 bound. Its related service modules also use rate_le and their own grid witnesses. |

SecurityBands2752 and SecurityClose2752 still reach the first three
consumers in the pinned source graph. The fourth is a direct consumer
outside those two closures. The port does not remove an import from
any of them.

The old rate_le target ZR = 1 + 29613885 / 10^13 accepts the new
one-block bound by exact cross multiplication. The old proof is
1,248 bytes. For the old row_le targets, compare the fixed-point
power numerator at each stored call count with the old witness
m × 2^k / 10^12. Rows 4, 6, 7, 12, 13 and 14 accept the new upper
bound. Rows 0, 1, 2, 3, 5, 8, 9, 10, 11 and 15 have tighter old
bounds, including the row used by Alias29Retry. The port leaves the
620-byte generic row proof and the 678-byte witness declaration in
place. These comparisons are exact and give no credit for a partial
legacy substitution.

| Lean source | Before | After |
|---|---:|---:|
| Standalone outside contribution | 40,457 | 21,510 for the two extracted modules |
| Numeric core on main | 0 | 11,290 |
| Real Sheet adapter on the capped branch | 0 | 10,220 |
| Legacy Alias29Powers | 4,195 | 4,195 |
| Excluded Alias29Signing | 5,663 | 5,663 |

The extraction reduces the outside contribution by 18,947 bytes
and adds 21,510 Lean bytes to the capped route. The table exclusion,
owner and scan obligations, and kernel validation are separate
from this source count.
