# RP-2. The shared opening comparison at fixed degree

Keep the installed width-16 suffix used by
sharedWidth for blocks at least two. The
remaining opening comparison is between the
three fixed-width block-one rows and one
common block-one page. No comparison that
replaces all three block-one decks by a
width-16 deck is needed.

## Exact sharing at block zero

At origin r the rate list in block zero has
only ordinary pairs, since the other counts
are zero. Its ordinary rate is zero by num.
The positive normalized schedule has only
the grade (0,0). The high branch is empty
because cut is n+1.

For the remaining grade, Direct.packet
rewrites the exact deck computation to its
rate coefficients and successor values.
Direct.rate uses Box.eval. Box.family_eq
identifies Box.eval u 0 with eval 16 0 for
every installed u. The normalization from
Packed.branchEq is denominator(0,r).
The next-state map at the fixed n and b = 0
has no width argument. The invoice is zero,
and the quotient rounding constant 12/Mₙ
is common. Thus applying the block-zero
row to a fixed common page one is exactly
width-independent at each origin.

The final sums still use their own exact
binomial weights and their own original
numerators. Width independence of this
row does not identify those root sums.

## Options for the block-one rows

For each block-one state, keep one exact
affine option per installed width, using its
own Direct.deck and its own normalized
coefficients. All its successors read the
same suffix page. If the common block-one
tick covers all three options, each width's
true page-one value is bounded by that tick.
The exact shared block-zero row then gives
one upper root page and three separate
root comparisons.

There is a second, one-sided reuse of the
rate-list calculation. At block one every
non-ordinary Packed.band rate divided by
den u 1 is the same rational at all three
widths. The denominators are divisible by
2048, so the factor den/2048 cancels.
The normalized ordinary rate is

    u / (4096·(u−1)).

It decreases as u grows from 16 to 64.
Therefore the normalized width-16 rate list
dominates the other two elementwise for the
same window. In the positive schedule,
replace only that list by its width-16
version and keep the original width's deck
function and successor map. Monotonicity of
visit and schedule proves the comparison.
This can share coefficient formation
without a comparison between different
width deck entries. It can enlarge the
block-one bound, so the root test still
has to pass.

The exact three-option version and the
dominating-rate version use the same
common page. Their cost and any excess
covered by the fixed final allocation
are alternative cases in one route.
Neither proof estimates the actual
common page, kernel footprint or packed
bytes. The installed programs, widths,
invoice and final security claim stay
fixed.
