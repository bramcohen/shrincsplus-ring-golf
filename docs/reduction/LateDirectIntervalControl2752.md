# RP-2. What the degrees 7 and 8 control exercises

A degrees 7 and 8 control tests the common
degree envelope, fixed numerator comparison
and frontier proof. It has a restricted
transition mix that matters for interpreting
kernel timings.

## No pooled successors on this control

For n ≤ 10, every fine low successor has
s ≤ j ≤ n and therefore uses next's fine
branch. At an opening block the high cutoff
is n+1, so there is no high term. At every
other fine block the high cutoff is 11−k.
Even the pooled rate list for that high term
has length at most n−k, which is strictly
below 11−k. Thus the fine row has no high
terms. Starting from the fine root origins,
induction on the covered transition support
never needs a pool state. This applies to
the shaped frontier as well as the earlier
pages when closing only the needed states.

Using the stated shaped fine families gives
5,792 suffix states at degree 7 and 8,028
at degree 8. Their union has 8,660 states.
At page one the union has 180 fine states.
The degree-eight upper bound summed across
the union is 1,087,120 grouped low positions
per suffix page before zero terms and sharing.
These are structural sums over the existing
shape formulas. They are not runtime or
packed measurements.

This control cannot price the positive
high and pooled evaluator. A subsequent
control including degree 11 would exercise
those branches. At that degree a positive
high grade can exist, and a low term with
s = 11 may already need the pooled branch.

## Reuse the unchanged terms at adjacent degrees

On a source window valid at both n and n+1,
the fine grade support grows by at most one.
The rate-list length grows from n−k−x to
n+1−k−x, and the cut can exclude the extra
grade. For a grade in their intersection,
depth and the first three successor counts
are fixed. Where shift or move clips the
last count, the two results have the form

    z₀ = min(c,t),  z₁ = min(c+1,t),

with nonnegative c on the admitted support.
The last count changes precisely at c < t.
In the depth-three branch also check the
associated zero-last-count tag. Every
remaining output field follows from the
same fixed source and grade. This identifies
which destinations actually differ, without
sampling the page values.

Partition the largest-degree coefficient
terms of a row into common destinations,
changed destinations and the extra grade.
Evaluate the sum over common destinations
once. Add the changed terms for the selected
degree, and the extra grade only where
admitted. Since each sum uses actual
nonnegative terms, this is exact regrouping
with no subtraction of upper bounds.
The invoice constant is still checked for
the selected degree. Count the common and
degree-specific terms separately in a
future kernel control.

## A smaller proved support by forward generation

Start with all exact root origins. For each
page before ten take the union of the
following destinations from its current
states. For a fine source, enumerate every
admitted low grade d with d ≤ n−k−x and
d < cut, then all s ≤ k+d, both output
bits and both raised tags. Insert the exact
next destination with j = k+d. In the
fine high branch enumerate cut ≤ d ≤ n−k,
all s ≤ k+d and both bits, inserting the
pool destinations. For a pool source use
the same high enumeration with cutoff zero.
These rules are finite, and every positive
term lies in the enumerated set by the rate
length, cut and deck-sum domains. Induction
from the root establishes coverage. No
selection based on a sampled visit is used.

Evaluating those finite shape rules, the
7/8 union has 9, 180, 1,136, 6,932 and then
7,716 states from page four onward. Thus the
frontier sees at most 7,716 states in this
union, before using any zero deck entries.
For the degree-eleven control the total
counts are 12, 310, 1,628 and then 9,956 from
page three onward. The pool counts are
0, 2 and then 24 from page two onward.
These counts are the mathematical domain
of the explicitly described generator.
The Lean coverage theorem still needs the
induction on that generator. An interval
option that adds destinations outside the
original degree supports must enlarge
these sets accordingly.
