# Audit of the lower builder endpoint argument

Reviewed ReaderBuilderEndpoint2752 at b312b218c with R3uSource2752
and R3uEntry2752 at a4561e219. The two stated implications pass
on paper. In particular, the same seed is needed for auxiliary
runs within one builder. It is unnecessary between the two
builders in the final stored-word comparison.

## Packet identification

Apply Builder.result to the run whose chosen word is f. The trace
inside ResultLeaf gives a single dispatch from the state carrying
the endpoints. commonTable applies to this trace, and ActiveEnds
gives EndRead at d. The table used with Builder.marks is that same
table from commonTable. It is immaterial which witness of the
existential cut is used inside marks, since CommonEnds quantifies
over every such result at the fixed seed, tree and group indices.

The address and last step, ordered by layer, are

| Layer | Digit | Rounds | Last step | Schedule argument |
|---|---:|---:|---:|---:|
| ht2 | 18+a | 53 | 52 | 0 |
| ht1 | 19+a | 42 | 41 | 0 |
| ht0 | 18+a | 53 | 52 | 0 |

Here 0 ≤ a < 3. SavedRuns at k = rounds l − 1 has suffix length
one, hence SuffixRun says exactly F k X = ys d. By foldStep and
Verifier.Absorb.query the schedule argument is rounds l − 1 − k.
The other step argument is k itself. For each r < 3 use
Builder.result's equation at 3a+r followed by disp.output.words,
as in Retained.triplesOfExports. The byte offset is

    24(plain l + 6) + 8(3a+r) = 24d + 8r.

EndRead then reconstructs the 129 bits by successive Euclidean
division by 2^64. The high quotient is 0 or 1. FoldRound.result
has the same natural value as project since the upper digit is
below 131 and 131 · 2^121 < 2^129.

## Which agreements are used

1. Within h, installedQueries identifies the lists at the original
   leaf entry and the entry with x1 reset to successPC. Both
   build_prefix traces have the required block count. Both states
   have identical seed words and x11. A5.agreement gives equality
   of the stored words.
2. At the modified entry replay the h prefix under any g agreeing
   on that list. The fresh g run and the replay both terminate at
   successPC because Built.pc clears only the low bit. Issue.end_unique
   therefore compares actual endpoints from the same state. There is
   no appeal to endpoint uniqueness at the ordinary builder return.
3. Within g, use A5.agreement to compare the modified-entry run with
   a buildOne run at the chosen leaf. The changed word has address
   0x10e8 + 8 · layer l, distinct from 16 and 24. Transport the
   seed words and x11 through the four entry steps. This gives the
   packet identification above with the original stored value.

## Forcing the existential witness onto the trace

The following abstract statement isolates the quantifier order.
Use classical membership and the opens of R3uSource2752.

```lean
theorem observed_witness {W : Type} (q : W → Query)
    (h : Hash) (bs : List Query) (N : ℕ)
    (stable : ∀ g : Hash, (∀ u ∈ bs, g u = h u) →
      ∃ w, N = (project (g (q w))).val) :
    ∃ w, q w ∈ bs ∧ N = (project (h (q w))).val
```

Choose z = 1 when N = 0 and z = 0 otherwise. Its projection
differs from N. Apply stable to the function returning h u on list
members and z elsewhere. Its witness must give a member since
the other branch contradicts the equality. Rewrite at that member.
Use W = PairWrite.Ends × BitVec 129 for each f and a. The witness
may depend on the auxiliary function. There is no exchange of
universal and existential quantifiers.

A simultaneous variant is available if a later application needs
one auxiliary function for all coordinates. There are at most
992 · 3 = 2976 output naturals. Among 0 through 2976 choose one
outside their image. Its 256-bit encoding projects to itself, so
the same off-list answer works for every coordinate. Neither form
proves the placement hypothesis.

Finally build.cut supplies the actual entry and built proofs. For
each coordinate compose observed_witness with the placed equality
at that very packet. This is storesTri. Apply word_of_triple on
each side with the common t to compare all nine words. Other memory
and keys remain unrestricted. This is a source audit only.
