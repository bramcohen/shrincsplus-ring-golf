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
The local check completes the step. Summing at `R_0) with
the existing nonnegative binomial weights proves the same result
bound as `result_le_shared`.

The positive-sum form is essential. In the surface definition,
`high` subtracts two natural-number prefixes
`f (n+1) - f c`. Replacing both prefixes with upper bounds does
not preserve this difference. Follow `high_mono_page`, which
first rewrites by `Larger.poolRowsEq` and uses the restricted
positive branch sum. Then apply the existing outward rounding.

## Storage and kernel work

The last `roundUp n` in `advance` makes the computed page values
multiples of `unitSize n`. A certificate page can store the
quotient and reconstruct a value as `unitSize n * code_b s`.
For `n = 28`, the common factor is `2^913`. Cancel this positive
factor when checking the final local inequality. Invoices and
intermediate terms still need their existing exact scale and
rounding, so do not cancel a factor before the final rounding
unless the corresponding division identity is proved.

The measured 169,392 shaped slots are a candidate storage count.
To price a checker, record the number of certified dependencies
and the maximum bit length after the conversion to quotients.
Any work to compute local cohort coefficients remains in the
budget. If computing them expands the previous dense kernel,
store shared coefficient rows or choose a smaller local
certificate. Pair the q=28 checker with the existing q=6
control and count only the incremental removed source.
[Shaped and dense estimates](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8295819959)
