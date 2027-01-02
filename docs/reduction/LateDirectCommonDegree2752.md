# RP-2. Constructing a common LateDirect page across degrees

Fix an interval [a,N] inside the installed range,
a block and one of its installed widths. Keep the
exact deck. The following comparison replaces
the assumption that the same state has the same
successors at both endpoints.

## Normalized branch coefficients under extension

In Packed.branchEq the ratio of the branch
numerator to Packed.scale is a schedule of
normalized pairs applied to a terminal
function F. The terminal function divides each
exact deck value H(e,l) by denominator(b,k+e+l).
Its denominator is independent of n.
In particular, for a fixed F the normalized
branch is monotone when additional nonnegative
rate pairs are appended.

For the proof, visit applies
F(e,l) + p₀F(e+1,l) + p₁F(e,l+1).
It preserves nonnegativity and pointwise order.
On a nonnegative input it also gives a
pointwise upper bound on its input. Induction
on the first list proves that the schedule
on an appended list is the schedule on the
extra pairs after the original schedule.
Apply the visit bound repeatedly to those
extra pairs.

For one fixed fine window, the rate list at
degree N extends the list at each valid
n ≤ N by ordinary pairs. The fixed cohorts
in rates are unchanged, and the final
replicate count increases by N−n. For a pooled
row with fixed k, the two initial hot pairs
are followed by cold pairs. When n−k is less
than two, its initial list is a prefix of
that same description. Thus the extension
property also holds for the pooled list.

## Bound the actual degree-dependent destinations

Take the union of the shaped states for all
degrees in the interval, page by page. A fine
state in that union always has within-N counts.
It need not be in the shaped support at N
itself. In particular a clipped last count
at a smaller degree can be off the N lattice.

For an original low summand fix the source
state, e,l and output coordinates (o,t,s).
Take the maximum of next-page envelope values
at the exact successor over all compatible
degrees in [a,N]. The maximum of an empty
set is zero. Compatibility means the source
and summand occur in that degree's exact
transition proof. The successor states all
belong to the next-page union by the shaped
closure theorem. A widening of this finite
set is valid if its additional members are
also in the chosen envelope domain.

Use these maxima in the exact positive deck
sum to define the common F(e,l). Within the
fine branch the larger degree includes all
original low summands. At block zero the
cut n+1 admits every feasible original
degree of the rate list, and at later blocks
the cut 11−k is independent of n. Termwise
comparison bounds the normalized branch
at degree n by the schedule of its list
applied to the common F. The extension
lemma then bounds it by that schedule at N.
The high branch uses the positive fallback
rewrite and the same extension. Its pooled
destination is independent of n once the
output count and bit are fixed. At the
opening the high term is zero.

The clipped fine destination is therefore
handled by a proved maximum before the
weighted sum. There is no use of monotonicity
in the last count of an arbitrary page.
The existing Ordered predicate compares
states with equal last count, so it cannot
justify replacing a clipped degree by the
single destination at N.

## Invoice and root conditions

The exact quotient comparison is also

    q ≥ (Iₙ + 12)/Mₙ + Lₙ/Dₙ,

with Mₙ = unitSize n, Dₙ the branch scale,
and Lₙ the positive continuation numerator
after factoring out Mₙ from the stored
page values. Bound the first term on the
whole interval using the original invoice
or an authorized proved upper invoice.
If the latter is Mₙ·jₙ, it suffices to
bound jₙ and use 12/Mₐ for the constant
part. At the terminal page the continuation
is zero. This compares an integer q to the
exact rational expression and therefore
respects both original outward roundings.

The normalized root weights can then
use the exact termwise maxima in
LateDirectRootWeights2752. The common page
and root inequalities still need to pass
the existing allocation. Maxima over
several distinct destinations can increase
the certificate bound. The single-degree
case recovers the original recurrence
conditions.

The kernel estimate must include the union
of the covered state sets and the work to
build the destination maxima. The earlier
q=28 count covers a single-degree shaped
control and cannot be quoted for the union.
The surviving invoice, deck and spill
suppliers must also enter the closure
budget. The proof gives a concrete interval
certificate condition without assigning
packed savings or extra μG to it.
