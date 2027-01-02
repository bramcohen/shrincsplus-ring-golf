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
Pair the q=28 checker with the existing q=6 control and count only the
incremental removed source.
[Shaped and dense estimates](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8295819959)

## Exact quotient test and arithmetic budget

The local test can avoid evaluating both ceilings on a large
continuation sum. Let U = `unitSize n`, D = `Packed.scale u b n 1`,
and assume D is positive. Store each next-page value as U times
its code. After rewriting the continuation in its positive-sum
form, use distributivity to express its exact cost as U times W,
where W is the same sum applied to the next-page codes. For
invoice charge C and proposed output code Z, the exact test is

```text
Packed.upward ((C + 12) * D) U + W ≤ Z * D.
```

In fact `roundLE` reduces the row bound to
`(C + 12) * D + U * W ≤ Z * U * D`. If `Z * D < W`, both that
inequality and the test fail because U is positive. Otherwise
subtract U times W, factor U from the right-hand side, and apply
`ceilLE` at denominator U. This gives the displayed test, including
the zero case. For b=10 use W = 0 because `advance` drops the whole
continuation. If W stores an upper bound on the scaled cost, the
sufficient direction is already `rowLE`. Thus even the approximate
variant can use the same integer test.

For a low row, let d = e+l and j = k+d. In `Packed.amount` and
`applyRow`, group coefficients by d, the outgoing s, the Boolean o,
and the tag class a = 0 or a > 0. At fixed d the state addressed by
`next` is independent of e and l. For the nonzero tag class,
`nextSame` identifies tags 1 and 2. The coefficient for each group
is the sum, over e = 0 through d and tags in its class, of the
original product of the unpacked rate coefficient, the two scale
powers from `amount` and `bump`, and `fetch`. This is an exact finite
sum reindexing by distributivity. Coefficients outside the support
of the rate polynomial are zero. The result uses only one quotient
lookup and multiplication per group. For pool lookups s > 10, one
may also merge both tag classes. The count below keeps both.

For a checked fine state with initial k, the number of low groups
is bounded by `4 * sum(d=0..c, k+d+1)`. Take c = n-k at page
zero and c = 10-k at all later pages. Summing this bound using the
directory counts by k gives 34,220 groups per root page, 203,984 per
opening page and 4,322,928 per nonterminal shared suffix page when
n = 28. The three-width total is at most 35,298,036 grouped
low multiplications. These bounds include zero coefficients and do
not price forming the groups. In particular, doing every low
dot product by a naive scalar loop needs its own kernel budget.
The existing `combined` in `LateDirectJumpRun` illustrates an
evaluation scheme using packed products.

The exact high dot product depends only on the page, width, input
Boolean, k and cut. Share it across all fine states with that
Boolean and k. Pool rows use cut zero as a separate entry. At q=28
there are at most 80 distinct high dot products per nonterminal
page, consisting of 58 possible pool inputs and 22 possible fine
inputs for k ≤ 10. Page zero has no high summands. Page ten has no
continuation. This bounds the complete three-width schedule by
880 high dot products. Publish the low grouping or packed block
count and the high sharing count with any kernel-time claim.

## The q=6 arithmetic control

The same proof gives a sharper pilot comparison when n ≤ 10.
The roots have no pool coordinates. For a fine state at either
the opening or a later page, every low successor has s ≤ j ≤ n,
so it is fine. At page zero the high range is empty as before.
At a positive page number, a positive high summand would have
e+l ≥ 11-k. But the length bound from the positive high sum
gives k+e+l ≤ n, and k ≤ n ≤ 10, so no high summand exists.
Induction closes the small-load family entirely on fine states.
The exact quotient test then has no high cost at these loads.

For n = 6, all page-zero fine successors have age three because
the root has x=y=0 and j ≤ 6. The opening has
`4 * sum(j=0..6, j+1) = 112` slots. The suffix count uses the
same three sums as for n = 28, replacing 28 by 6 in the
remaining capacity and bounding the age-three total by
min(9,6). The three age counts are 208, 1,096 and 2,632,
so each suffix page has 3,936 slots and all three widths
together have at most 35,781 slots.

To compare arithmetic on the same basis, take
`c = min(n-k, 10-k)` in the low group bound at positive
page numbers. The root, opening and a nonterminal suffix
page have respectively 560, 10,528 and 407,632 low groups
as upper bounds. The shared three-width schedule therefore
has at most 3,294,320 grouped multiplications, before
coefficient construction, and no high dots. On these
analytic envelopes q=28 has about 4.45 times the slots and
10.71 times the grouped low terms of q=6. The slot and term
ratios are not kernel-time ratios. Compute the coefficient
and large-integer costs at both loads before projecting time.

## Using the established full PageBelow theorem

There is a second way to connect the closed family to the
existing `result_le_shared`. Define total pages backward.
At a shaped coordinate in page b, return the checked code
times the unit. Outside that shape, return the value of
`advance (sharedWidth u b) b n (A b) (I b)` on the already
defined total page b+1. Use zero at page 11. At each out-of-shape
coordinate the required full-page inequality is equality by
definition of this extension.

At a shaped coordinate, apply the positive-sum locality
argument above. For every supported successor the recursive
page equals the stored code, by closure. Replacing each
supported successor by its code gives the checked left-hand
side. At b=10 the continuation is absent. The two branches
prove `SharedUpper` itself, so the existing full-page induction
and width transport apply. The checker and root sum use
only the shaped codes. The off-shape extension belongs in
the proof and never needs to be evaluated by the executable
certificate. If using the computable upper invoice, first
establish `SharedUpper` there and then use
`advance_mono_invoice` to transport the result to the original
invoice provider.
[Full-page extension idea](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8296359095)

## Merging terminal invoice coordinates

For `Low.spanInvPage` at b=10, every checked value is just
`roundUp n (I(s) + 12)`. The invoice for a fine state uses
the pooled value at the triple `(i,k,x+y+z)` except when
`Numeric.eligible age w` is true. In the ineligible case,
equal triples give equal terminal values regardless of the
remaining window fields. The checker can therefore use a
terminal key with three alternatives:

- pool (i,k);
- ineligible fine (i,k,x+y+z);
- eligible fine (i,age,w), keeping the full window.

Every shaped successor still has a defined code. The
already-proved base check is evaluated at one representative
of each key, and the equality above transports it to
the other fine states. In the eligible alternative keep the
full tagged window since the invoice uses `Twin.pack w`.

At n=28, the pool has at most 58 keys. Fine states have
k ≤ 10, and the count invariant gives x+y+z ≤ 28-k,
so the ineligible keys number at most
`2 * sum(k=0..10, 29-k) = 528`. Eligible states have
age three, k ≤ 3 and k+x+y+z ≤ 8. Within the shaped envelope
let j=k+x, where j≤5. The additional x≤5 condition follows.
The number of eligible keys is at most

```text
8 * sum(j=0..5, (min(3,j)+1) *
                 sum(y=0..8-j, 1+2*(8-j-y))) = 5312.
```

This bounds the shared terminal page by 5,898 assessed keys,
saving at least 11,432 slots from the prior shaped upper
directory's terminal bound. The full three-width ceiling
becomes 147,901 keys. The worst-case nonterminal grouped
term count is unchanged. This refinement applies to the
specified invoice representation and requires no equality
for the original physical invoice below it.

## Combining the stronger reachable shape and the terminal quotient

The [stronger shape](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8296384740)
can be used with the terminal quotient. Write J for the
destination k+x. At incoming depths one and two, the lower
lattice inequalities follow as described in that proof.
For depth one with J≤5, failing the depth-increase guard
requires J+old.x+old.y≥10. At depth two the old age is one
and old.k+old.x≤J+y. Consequently the old lower lattice
cap transfers to the new cap because
`n-J-y ≤ n-old.k-old.x`; taking the minimum preserves the
lower bound. The page-one age-one states have old.k+old.x≥10
and so cannot increase to depth two at the following step.
Depth three at page two copies an old y of zero.
At later depth-three destinations old.k+old.x≤5,
so the copied y=old.x is at most five.

The nonterminal stronger envelope has 2,708 fine states at
page two and 15,764 per page from page three onward,
with up to 58 pool states. In the terminal eligible sum
the y limit becomes `min(5,8-J)`, making 5,152 eligible
keys instead of 5,312. Together with the same 528
ineligible and 58 pool key bounds, the terminal has
at most 5,738 keys. The full q=28 three-width count is
at most 122,621 keys.

Summing the exact same low-group upper formula by k on the
new shape gives 631,936 groups at page two and 3,936,288
per nonterminal later page. At the root, the only rates are
`Packed.old u 0`, which are zero on both Booleans because
`num u 0 = 0`. The rate polynomial is identically one.
Only e=l=0 contributes, so the root group bound improves
to `4 * sum(k=0..28, k+1) = 1,740`. Retaining the opening
bound and all seven later nonterminal pages, the three-width
group bound improves to

```text
3 * (1,740 + 203,984) + 631,936 + 7 * 3,936,288
  = 28,803,124 .
```

The coefficient vector can be shared by the multiset of
rate pairs, with the input Boolean and k kept in its key.
At fixed stage, load and width, `Packed.value` is the
product of `1 + p * E + q * T` over the pairs (p,q).
Permuting the factors preserves this product, `Packed.base`
and `Packed.packed`. A pair (0,0) has unit factor and
can be dropped, as at page zero. This proves that sorting
and coalescing identical nonempty rate groups gives the
same coefficient vector. The actual `next` lookup still
uses the original window. The earlier coefficient-key
counts used equality of the rate list and a larger shape.
Their kernel timing cannot be inferred from the smaller
bounds here.
[Shared coefficient route](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8296406017)
