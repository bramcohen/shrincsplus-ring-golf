# Counting at a fixed ticket

This develops the first two steps of [RetainedContact](RetainedContact2752.md)
for the input `Retained.Physical.Data.physicalCap`. The input ranges over
all admissible timelines. The numerical cutoffs used later do not restrict
it.

## Approach

Keep the tape and the full eleven-block mask on each term. Sum the
guards and all routes of a given tag together. Compare the number of
rank choices on each side before applying the direction prices. This
allows zero guard, front and miss prices.

The counting comparison uses the same exact projected rank pool for
normal, compulsory and free changes. A near tag has two accounts, one
per Boolean exit. Each account has half of the front allowance. In the
free case both accounts can have the same change.

## Estimate and checks

Projection and unused-bit completion are identities or injections, so
they need no slack. To check the separate word-completeness input, the
width 32, load 29 book gives these lengths before and after resolving
keys.

| Coverage | Length |
| --- | ---: |
| 206, 207, 208 | 398 |
| 209, 211, 214 | 403 |
| 217, 220 | 408 |
| 224, 225, 227 | 429 |

The Lean test checks equality of the two lengths directly. It also
checks that all 36 dates have one of the listed coverage values.

## Comparison

Fix a ticket, a tag, and one change. Write P for the cardinality of
the full rank pool, V for the product of the 11 projected rank
volumes, and J for the number of moves below. Let i range over a
finite list of terms with nonnegative weights wᵢ, including the uniform
tape probability. Write Mᵢ for the required mask, bᵢ for the number
of full pool choices giving Mᵢ, and H for this account's front price.

The injection of projected ranks gives, for each i and each move y,

    bᵢ V ≤ P Σₓ [fits(i,y,x)].

A move first completes each draw by flipping any bits outside its
read interval, then permutes the additional arrivals and pads their
unused prefixes and the compulsory prefix. Only bits strictly after
the divergent bit, or strictly before entry, are free. The read end
is therefore invariant, so each flip is its own inverse. The
permutation leaves both the intersection of miss sets and the sum of
survivor counts invariant. Every move preserves the evaluated mask
and the price. We count moves with multiplicity, even when a draw
is repeated. Each unused prefix receives an extra uniform flip at
the padding step. This permutes its already uniform words.

For a fit, x must have mask Mᵢ and the exact cost obtained by using
the observed block charges for Mᵢ. Also its moved draws must track
the named labels of i. Write Cᵢ(x) for the sum, over completions,
of the products of named counts over blocks. The label bound gives

    Σᵧ [fits(i,y,x)] ≤ [M(x) = Mᵢ] Cᵢ(x).

When the cost test fails for M(x), no term fits. Otherwise the
remaining chronological inequality needed at x is

    Σ_{i : Mᵢ = M(x)} wᵢ Cᵢ(x) ≤ J H V shiftCost(x).

The right side uses the direction prices after canceling V.
Multiplying the projection inequality by wᵢ, summing over terms and
moves and applying this last bound gives

    J V Σᵢ wᵢ bᵢ ≤ P J V H Σₓ shiftCost(x).

Only J, V and P need to be positive. Dividing gives the required
account bound. Summing the two accounts for a near tag gives the
Boolean average.

## Remaining obligations

`Concrete.physical_of_chronological` supplies the tape and mask
decomposition, including the near-label assignment. Its remaining
hypothesis `Concrete.chronological` requires the per-history budget
for the normal account and for each near account separately.
These are the chronological, matching and root estimates of
[RetainedContact §§3–6](RetainedContact2752.md).

## Counting the moves in a block

Fix the history, tape, compulsory label (if any) and ordering of
additional labels. A draw has a set of observed coordinates, including
the divergent bit if it diverges before the end of the block. For an
observed set of size L, the matching fill has multiplicity zero if
there is any disagreement there, and multiplicity 2^L otherwise.
Indeed the xor value off the set is forced, and the value on the set
is ignored. An independent prefix pad leaves the observed set alone
and contributes 16 choices. These facts apply also to L = 0.

Write C for the entering count, m for all arrivals, f for the number
of compulsory arrivals (zero or one) and l = m − f with natural
subtraction. There are l+1 prefix pads. Even a missing compulsory
draw has a fill and a pad. Thus after removing the pad volume, each
valid ordering contributes the product of the powers 2^L, times 16
when the compulsory draw is absent. The only further test on the
ordered arrivals is the equality of their recorded and requested
turns. Summing the valid orderings over the blocks factors by
independence of the fills.

On the price side, after removing the same pad volume, multiply the
direction price by 16^(C+l+1) l! for the fills and permutations.
The result is

    16^(l+1−m) · (p−C)_l / 4096^l.

This equality needs no positive lower bound on p−C. The exponent is
nonnegative since f ≤ 1. When m ≥ f, it is exactly 1−f, accounting
for the same unused compulsory fill as on the counting side. Keeping
the exponent as l+1−m lets the price identity apply before checking
feasibility.
