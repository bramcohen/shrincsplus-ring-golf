# Pooling a step earlier in the H3 prefix

Use HeavyFusedClose, at an open phase-two t. There is no cut
at the next date, which closes. Group the retained sources
by all non-mask fields after reset. In one group write k for
the center and s for that state with marks erased. An item
has marks m and integer mass w. Let a be its active length.

For each split of m.active, put h equal to its survivor count
and restore the original retired list. Write u for the resulting
marks. A move v after i survivors has the same coefficient
v.weight / 2^v.shift for every item and split, with base one.
Use i from zero through k. The multiplicity of this split is

    B(i) = choose(k−a,i−h) if h≤i≤h+k−a, and zero otherwise.

Indeed the change of variable from the anonymous count j is
i=j+h. It is injective and stays in range by h≤a≤k. Only
moves from uniformMoves(s,i) are used. The marks entering
the next date are the sorted update of u by v.check at bit 4.
The non-mask fields entering that date are those of the target
of v on s with empty input marks. The count invariant follows
from fits_moves and h≤i, and reset distributes over masking.

For each i, check and destination center, collect the triple
of next-date prices Skip, Old, Join from HeavyClosePool, summed
with multiplier w B(i) over the splits of all items. This triple
does not depend on any other destination field. For each v
multiply the triple by its coefficient, rounding each component
up separately. Insert the result at the non-mask destination
into the existing closing pool. Correctness follows by expanding
the first step by step_nested and the second by source_eq. By
linearity of linear in the triple, all sums over items and
splits commute with this continuation. The rounded components
are upper bounds for the exact rational components. The
continuation is monotone on nonnegative tests because every
move factor is nonnegative. Thus the two-step dual inequality
holds with the same drop allowance at t and no drop at t+1.
No comparison of the two differently rounded integer layers
is needed. Keep the original count tests on every emitted move.

For an efficient evaluation, the Skip and Join columns need
only the unsplit marks after the first update. Their combined
multiset is invariant across splits, except for an Old update,
which requires i=k and hence the unique fully surviving split.
The sum of B(i) over splits is choose(k,i) by splitBinomial
on an indicator. For a destination center above three the Old
column equals Skip as well. Otherwise only i up to three can
contribute and the small exact sum over splits is used. Cache
these columns by mask, k and alphabet with final-date status.
This last shortcut is optional for the basic inequality.
