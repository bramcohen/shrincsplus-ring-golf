# A local proof for the shaped Late.direct checker

This is an approach for RP-2. It retains the existing Late.direct
ceilings and targets zero μG change. Pinned packed and kernel
measurements still need a pilot.

## The full page-order condition is larger than the cache

`LateDirectPageOrder.PageBelow n` compares all fine states
`(i, age, w)` with `w.k + w.x + w.y + w.z ≤ n`, and all pool
states `(i,k)` with `k ≤ n`. The fine condition has no bound on
`age` or on the three tag fields. In contrast,
`Uniform2752LateDirectLow.memoize` stores only ages 1 through 3
and tags in {0,2}. Its fallback recomputes the original page at
every other argument.

Consequently, a shaped certificate for the states actually needed
by the starting sum cannot directly supply `SharedUpper`.
Extending it by the original page off the cache can also preserve
the expensive evaluation. The route needs an analytic outside
bound or a restriction to a proved transition-closed family.

## Exact restricted induction

A checker can index a page by the sum of its fine and pool
coordinates. Write `get P s` for the page value at such a state.
Use one finite set `R_b` of needed states for each page number
`b = 0,...,10`. The following are the three obligations.

1. Every `fine false 3 (origin k)` with `k ≤ n` lies in `R_0`.
2. At each `s ∈ R_b` for `b < 10`, the local proof of monotonicity
   for the continuation of `advance u b n A I` uses only states
   in `R_(b+1)`. Express the dependency through the positive
   sums proved by `low_mono_page` and `high_mono_page`. For the
   former the lookup is `next`, which uses `pool` for `s > 10`
   and `fine` at the shifted window otherwise. For the latter the
   lookups are pool states. Include all addressed terms with
   nonzero coefficient, or prove a separate upper contribution
   for terms left outside. An empirical list of visited keys
   does not prove this closure.
3. At each `s ∈ R_b`, check the local inequality
   `get (advance (sharedWidth u b) b n (A b) (I b) (X (b+1))) s ≤ get (X b) s`.
   The check uses the same valid deck, upper invoice and rounding
   functions. At page ten the continuation is dropped by
   `advance`, so no page-eleven table is needed.

For the reverse induction, compare the real page and `X b`
only on `R_b`. The case at page ten uses the terminal dependency
rule and the local check. At earlier pages apply the induction
hypothesis to the next states in obligation 2. The nonnegative
branch sums transport those inequalities. The two
`advance_*_le_sixteen` lemmas change the width where required.
The local check completes the step. Summing at `R_0` with
the existing nonnegative binomial weights proves the same result
bound as `result_le_shared`.

The positive-sum form is essential. In the surface definition,
`high` subtracts two natural-number prefixes
`f (n+1) - f c`. Replacing both prefixes with upper bounds does
not preserve this difference. Follow `high_mono_page`, which
first rewrites by `Larger.poolRowsEq` and uses the restricted
positive branch sum. Then apply the existing outward rounding.

## A transition-closed envelope by page

The following explicit family supplies obligation 2 without a visited-key
trace. Every fine state respects the count bound and has all three tags
in `{0,2}`. Keep both Boolean values unless specified otherwise.

| Page | Fine states | Pool counts |
| --- | --- | --- |
| 0 | `fine false 3 (origin k)` for `k ≤ n` | none |
| 1 | Age 1 with `k ≤ 10`, `y = z = ty = tz = 0`; age 3 with `k+x ≤ 9`, `y = z = ty = tz = 0` | `10 < k ≤ n` |
| 2 through 10 | Age 1 with `k+x ≤ 10`, `y = ty = tz = 0`; age 2 with `k+x ≤ 5`, `k+x+y ≤ 9`, `tz = 0`; age 3 with `k+x ≤ 5`, `k+x+y+z ≤ 9`, `z = 0 → tz = 0` | `k ≤ n` |

To prove closure, take a retained low summand with `j = w.k + e + l`.
As in `low_mono_page`, its finite range gives `s ≤ j` and `j+w.x ≤ n`.
For a shift, the first two counts sum to `j`. The third count is zero
at depth one and `w.x` at depths two and three. The last count is
capped by `n-j` or `n-j-w.x`, so the count bound is preserved.
`Badges.raise` puts the new first tag in `{0,2}`. The other tags
are zero or copied from the old tags. If `s > 10`, the successor
is the pool lookup at `s ≤ n`.

At page zero, `cut 0 n k = n+1`, so the positive high branch has
no terms. In a fine successor the root age three yields depth one
or three. At depth one the old `x` and `y` are zero, and at depth
three `move` has `w.x = w.y = 0`. Thus in both cases the last two
counts and tags are zero. Depth three also requires `j ≤ 9` by
`depth`. All destinations lie in the page-one row.

At `b ≥ 1`, the retained branch has `e+l < 11-w.k`. A retained
summand can therefore exist only when `w.k ≤ 10`, and `j ≤ 10`.
At depth one the required shape follows from `shift`. Depth two
requires `j ≤ 5` and `j+w.x+w.y ≤ 9`, and gives `tz = 0`. Depth
three has the same guards. Its last count is at most `w.y`, and
`move` sets `tz = 0` when that count vanishes. The positive high
branch from either kind of source uses only pool states with
count at most `n`. Page ten requires no outgoing states.

## A smaller directory from the rounding lattice

At depth one or two, `shift` gives a last count of the form
`min r (up4 v)`, with `r = n-k-x-y`. Since `up4 v` is a multiple
of four, the last count is either a multiple of four or is exactly
`r`. This holds for every incoming low edge without imposing any
extra condition on its source. Restrict those ages in the later
pages by `z % 4 = 0 ∨ z = n-k-x-y`. At page one, further restrict
age one to `10 ≤ k+x`. From the root, `j ≤ 9` always gives depth
three, so depth one requires `j ≥ 10`. All transitions in the
proof above still land in the refined family.

For `n = 28`, let `M(r) = 1 + ceil(r/4)`. The permitted last
counts consist of the multiples of four up to `r` and the endpoint
`r`, counted once if it is itself a multiple of four. Their number
is `M(r)`. The root has 29 slots. At page one, age one has
`4 * (sum(k=0..10, 29-k) - sum(j=0..9, j+1)) = 836` slots,
age three has `4 * sum(j=0..9, j+1) = 220` slots, and the pool
has 36 slots. This gives 1,092 slots at page one.

For each of pages two through ten, let `j = k+x` in the following
counts. There are at most

- `4 * sum(j=0..10, (j+1)*M(28-j)) = 1,768` age-one slots.
- `8 * sum(j=0..5, sum(y=0..9-j, (j+1)*M(28-j-y))) = 7,664` age-two slots.
- `8 * sum(j=0..5, sum(y=0..9-j, (j+1)*(1+2*(9-j-y)))) = 7,840` age-three slots.
- `2 * 29 = 58` pool slots.

This gives at most 17,330 slots per suffix page and 157,091 slots
for one eleven-page run. The existing `suffixPage` schedule uses
the same width-16 decks and invoices at pages two through ten for
all three widths. Sharing those nine pages and keeping three copies
of pages zero and one gives at most 159,333 slots for the full q=28
three-width control. This counts mathematical slots with an explicit
closure proof. A checker still needs an index representation, the
local branch sums, and a paired kernel and size measurement.

## Storage and kernel work

The last `roundUp n` in `advance` makes the computed page values
multiples of `unitSize n`. A certificate page can store the
quotient and reconstruct a value as `unitSize n * code_b s`.
For `n = 28`, the common factor is `2^913`. Cancel this positive
factor when checking the final local inequality. Invoices and
intermediate terms still need their existing exact scale and
rounding, so do not cancel a factor before the final rounding
unless the corresponding division identity is proved.

The earlier 169,392-slot estimate used a different shaped directory.
To price a checker, record the number of certified dependencies
and the maximum bit length after the conversion to quotients.
Any work to compute local cohort coefficients remains in the
budget. If computing them expands the previous dense kernel,
store shared coefficient rows or choose a smaller local
certificate. Pair the q=28 checker with the existing q=6
control and count only the incremental removed source.
[Shaped and dense estimates](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8295819959)
