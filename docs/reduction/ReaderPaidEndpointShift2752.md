# Snapshot endpoint tags are independent of the quarter shift

For each layer below 4 the representative endpoint `q_end l n i j`
is a WOTS chain query. The existing classifier lemma gives its
layer, tree, leaf, digit and final step directly from the address.
Its kind is in `G2752`, so `hG` gives no row classification.
By contrast every quarter query has a leaf classification by
`ringRowAt`. The endpoint is therefore fixed by the seed-indexed
quarter shift. It is also disjoint from coefficient installation:
a coefficient request has kind .prf, which is distinct from a
WOTS chain kind. These arguments apply to all four layers,
including HT3.

The exact snapshot equation is

```lean
theorem shift_endpoint_eq_reference (u : Snapshot (domain a Q) coin)
    (s : SeedWords) (l n : ℕ) (hl : l < 4)
    (i : Fin (leaves l)) (j : Fin 3) :
    shift a Q s u.posteriorOrdinary (endpoint (bank a Q) l n i j) =
      u.reference (bank a Q) (q_end l n i j)
```

Unfolding `tau` applies `project` to this reply at every pair
of indices. Hence we also have the functional identity

```lean
tau (bank a Q) l n (shift a Q s u.posteriorOrdinary) =
  fun i j => project (u.reference (bank a Q) (q_end l n i j))
```

For a lower paid builder, suppose its physical lead and resulting
built state are given, and the three stored words for each final
chain reconstruct this projected reference value. Rewriting by
the tag identity gives `storesTri` for the exact shifted
`tau`. Those are the three witnesses of `TaggedLeaf`.
The existing [builder endpoint argument](ReaderBuilderEndpoint2752.md)
describes how to identify the physical stored words using placed
terminal replies. The present result connects those canonical
endpoint replies to the reader's actual shifted tag and requires
no premise about the shifted values at any other coordinate.
