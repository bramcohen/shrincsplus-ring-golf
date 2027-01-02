# Monotone pricing on the two mask classes (6.2.2.13)

Let quiet q ys set position q to zero, leaving lengths fixed and
doing nothing if the position is absent. For all finite lists,

    dot xs ys = xs.getD q 0 * ys.getD q 0 + dot xs (quiet q ys).

Induct on ys and split xs and q. The empty cases use default zero.
At zero split the head. At a successor apply induction to the tails
and commute the first two summands. Likewise prove that pointwise
inequality on the zero-extended xs implies inequality of dot
against any ys, shifting indices for the tails.

Set q = required M, ys = effective M.free cost. If M.free is zero
or a single valid bit disjoint from q, cost has length sixteen,
and the block is not last, then

    splitWith M cost row =
      (row.getD q 0 * cost.getD q 0, dot row (quiet q ys)).

Use clearAt to identify ys[q] with cost[q]. Substitute the first
identity and cancel the exact first summand. In particular

    theorem splitMono (M : MatIn) (cost x y : List Nat)
        (hf : M.free ∈ [0,1,2,4,8]) (hc : cost.length = 16)
        (hd : required M &&& M.free = 0)
        (le : ∀ i, x.getD i 0 ≤ y.getD i 0) :
        (splitWith M cost x).1 ≤ (splitWith M cost y).1 ∧
        (splitWith M cost x).2 ≤ (splitWith M cost y).2

On a last block all of dot goes to the left. Else use the
decomposition and pointwise monotonicity. No inequality is
transported through a subtraction of two varying quantities.
