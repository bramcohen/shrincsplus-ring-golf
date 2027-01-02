# Canonical endpoint classes and placement

This is the schedule step of
[ReaderBuilderEndpoint2752](ReaderBuilderEndpoint2752.md), with the
zero-trace occurrence made explicit in the contract.

For `l < 4`, `n < treesL l`, `i : Fin (leaves l)`, and
`j : Fin 3`, let

```lean
endpointClass l n i j := idxL l n i.val (18 + l % 2 + j.val) (stop l)
```

The WOTS classifier identifies `q_end l n i j` as the chain
query at that address. Its tree, leaf and digit are smaller than
the classifier's word bounds, so its remainders are unchanged.
Check the four layers: `leaves l = htN l`, the final three
digits are below `chainsL l`, and `stop l + 1 < widthL l c`
at each final digit `c`. The resulting class is
`some (endpointClass l n i j)`.

For any table `H`, if `q` occurs on the all-tree walk and
`cls q = some k`, the classified list contains `q`. At an
index witnessing this membership, `ordered_get` equates its
class with the index. The exact classified length gives
`k < total`. Thus the schedule's true packet at `k) for `H`
is precisely `q`. Applying this fact with the zero table gives
`d0 k = q_end l n i j` provided the canonical endpoint occurs in
that walk. Conversely `d0 k = q_end l n i j` and `k < total`
give its occurrence by the definition of the indexed query and
the classified length. This equivalence separates the concrete
zero-walk occurrence proof from the schedule bookkeeping.

Now let `H` be the placed table. A physical query on its all-tree
walk with class `endpointClass l n i j` is the true packet for
that class. If the canonical endpoint occurrence has been
proved on the zero walk, `all_placed` gives the reply at this
physical query as the unplaced reply at `q_end l n i j`.
The zero-walk occurrence itself requires the induction through
the zero-answer chains and is a separate obligation.
