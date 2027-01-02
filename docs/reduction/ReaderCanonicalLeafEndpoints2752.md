# Canonical endpoint values in the evaluated leaf program

This is the endpoint calculation in PR #681. The interface takes
the supplied endpoint word equality from PR #680. It does not
depend on a particular implementation of the normalization.

For raw r, ordinary hash H and m = TopReplay.mixed r H, write

    c = 18 + L % 2 + j.val
    k = idxL L n i.val c (stop L)
    rows = evalWithAnswerFn m (leafL L n i.val (refCo m L n i.val)).

For L < 4, n < treesL L, i : Fin (leaves L), j : Fin 3, and

    Y (endpoint hb L n i j) = UpperWalk.feedAt r H k

prove

    ((rows.getD c []).getLastD 0).toNat = (tau hb L n Y i j).val.

This is an equality of the natural values of the stored fields.

## Chain induction

For chain c in range, let N be a positive remaining count, s its
starting step, X its starting node and es its already computed
chain endpoints. Assume the chain is Listed in allTrees and
s + N = widthL L c − 1. Its evaluated list ends at

    chainNodeOf (feedAt r H (idxL L n i.val c (widthL L c − 2)))

with any default for getLastD. Induct on N. With one step, the
chain evaluates to [X, chainNodeOf (m q)] where
q = stepL L n i.val c s es X. Listed.parts gives membership of
q and cls_step gives its exact class because s + 1 < widthL.
Since s = widthL − 2, fedMixed rewrites the answer at this step
to the claimed one. With at least two steps use Listed.parts twice
to obtain the recursive Listed witness after the first answer.
The new starting step is s+1 and the count is N−1. Rewrite the
evaluated list as X cons the recursively evaluated list and
apply the induction hypothesis with the head as its default.
The chain equations show why the default is irrelevant.

## Column induction

For chainsLs with k remaining columns from d and d ≤ c < d+k,
its evaluated entry c−d ends at that same chain endpoint,
provided c < chainsL L and the whole block is Listed.
Induct on k generalizing d and es. Expose the first chain and the
tail with Listed.parts. If c=d, getD selects the head and the
chain induction applies at step 0 with width−1 positive.
If d<c, rewrite c−d = (c−(d+1))+1 and recurse on the actual
updated endpoint accumulator es ++ [head.getLastD 0]. For leafL
start at d=0 with k=chainsL L and use leafListed.

By the explicit four layer cases, i.val < htN L and c < chainsL L,
and widthL L c − 2 = stop L because c is positive. Rewrite the
feed word by the supplied endpoint equality. Finally unfold
chainNodeOf and project. The extract formulas give the same low
and high terms, with the multiplication in the opposite order.
The sum is bounded by 131 · 2^121, hence by 2^129, so toNat after
ofNat applies without truncation.

The layerLeaves indexing theorem and the physical stored-triple
transport are subsequent steps.
