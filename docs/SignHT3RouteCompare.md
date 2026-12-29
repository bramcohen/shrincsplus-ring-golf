# Comparing HT3 trees through the 412 opening routes

[`Roots.eq_iff_routes`](../src/SignHT3RouteCompare.lean) starts with
`Roots s c`, a pair of trees represented by the two selected records
in the signer. For a proposed scan `S` and result `t`, the equation
`c = S.chosen t.out` is equivalent to these two checks.

* The ordered root values `(c.1.val, c.2.val)` equal `S.pair t.out`.
* For each row `r < 412`, let `(side, bs) = route r`. Select the
  indicated subtree of each pair. The represented tree on `bs` and
  the proposed tree on `bs ++ [false]` must return the same list of
  sibling values and the same nonce.

The checks remain obligations for a particular scan. The theorem
does not assume that its chosen trees already have the signer’s
shape. It also leaves the cached leaf list as a separate question.

## Why one extra direction matters

At the end of a route, `VT.path` returns `([], 0)` both for a leaf
of nonce zero and for an internal node with no remaining directions.
An extra direction has no effect at a leaf. At an internal node it
adds a sibling. This rules out a deeper proposed tree, and the
sibling count also detects a route ending too early.

[The row mapping](../src/SignHT3TipRoutes.lean) covers heap indices
512 through 823 for rows 0 through 311, and indices 412 through 511
for rows 312 through 411. At each fork, a route through either child
reads the other child’s value. Removing that last sibling from the
bottom-up list gives the comparison for the rest of the route.
Induction recovers both subtrees and every nonce.

## From a matched root to the opening

[`Roots.from_routes`](../src/SignHT3RouteOpening.lean) takes the two
checks, the represented pair, the ready state, first matching
indices and workspace. For a fixed HASH it applies the
[first-salt execution](../src/SignHT3FirstSalt.lean). Either the
signer reaches the HT2 call with the represented siblings, nonce
and opposite value, or it exhausts all salts and rejects. Both
branches retain the instruction and cycle bounds and exact HASH
charges.
