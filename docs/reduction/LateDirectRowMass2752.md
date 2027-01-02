# RP-2. A uniform small check for LateDirect row sums

The precision bound in `LateDirectMantissaError2752` needs an
upper bound on the sum of each normalized continuation row.
The forward-mass rounding allowance can use the same bound.
The following reduction leaves at most 58 row-sum checks per
distinct operator, independent of the shaped directory size.

## One list dominates the low and high lists

Fix a block and width with the installed deck at capacity 28.
Let alpha be the nonnegative normalized ordinary rate
`Packed.fraction (den u b) (Packed.old u b) false`, and set

```
h = max(alpha, 4/2048)
l = max(alpha, 1/2048).
```

For r remaining positions use the list `L_r` of diagonal
pairs, with `min(2,r)` copies of `(h,h)` followed by
`r−min(2,r)` copies of `(l,l)`.

On the earlier shaped domain, both `rates` and
`Packed.pool u b n k (n−k)` have length n−k−x and n−k,
respectively. The first equality uses y = 0 at age one.
The normalized fine list has at most two exceptional pairs
with a coordinate above l. At age one these are its first
last-cohort pair and the first pair of the remaining
last-cohort list. At ages two and three each of the two
cohorts contributes at most its first pair. The remaining
cohort positions use `Packed.band` with value one, and
the ordinary positions have rate alpha. Both coordinates
of every exceptional pair are at most h by the installed
band formulas and tags in `{0,2}`. The pool list places
all exceptional pairs in its first two positions, and
also satisfies these bounds.

Permute either list to move the exceptional pairs first.
The visit commutation proof preserves its normalized
schedule. Each resulting pair is bounded componentwise
by the corresponding pair of `L_(n−k)`. If fewer than
two exceptions remain, use `l ≤ h` for the other hot slot.
The schedule on nonnegative terminal values is monotone
in those pair coordinates. Appending the nonnegative
remaining pairs also increases the result by inserting
positive operators with the identity as a summand.

## Use one full branch per input count and flag

In the continuation evaluate the page with all values one.
Every `next` or pool lookup is then one. At each e,l the
same positive deck sum is used in the low and high parts.
After `Packed.branchEq` its terminal value has the
denominator for `k+e+l`, independent of the ambient
degree. The low part uses it below the installed cut. The
high part uses it at or above the cut by `Larger.poolRowsEq`.

Bound each masked schedule by the schedule using
`L_(n−k)`. Since the schedule is linear in the terminal
function, those two new masked terms add up to the full
schedule on the unmasked deck sum. The pool row is bounded
by this same full schedule. At block zero the high mask
contributes zero. At block ten take row mass zero directly.

The list `L_(n−k)` is a prefix of `L_(28−k)`. Appending
its remaining nonnegative pairs and using the fixed deck
capacity gives an upper bound valid across every smaller
degree with that input k. Thus for each distinct operator
one can check the maximum of only the 29 counts and two
input flags at capacity 28. One proved bound per operator
can then be used on all covered degrees and tag groups.
Using the established equalities at blocks 5–7 and 8–9,
the shared width-16 suffix has five such operators. Three
widths at each of blocks zero and one give at most eleven
operators and 638 unmasked sums in total.

Positive row sums can be checked by the normalized
schedule or exact natural coefficients. This counts the
tests before doing the arithmetic. Their values, the
resulting precision margin and kernel cost remain open.
