# Compare predicted and physical offer answers to their common length

Use the existing `Predicts` abstraction for a catalogue of lower-tree
records, a reference state, and an ideal answer table. The physical
`NativeOfferTape` supplies the deterministic seek from each round's
start state, its first stopped index, the physical root hit and the
recursive heap after resuming. Add the frame fact `Preserved s o.state`
for each retained hit `o`, where `s` is the initial lower seek state.
The current seek preserves that frame through `SearchSpan.transfer`.
For the tail, compose `RepeatAt.frame` with the inductive frame facts.
For `LowerOfferSplit`, compose once more with the builder and setup
frame to use the A5 entry as reference. The empty offer list is vacuous.

At a nonempty ideal list `x :: xs`, replay the predicate `A · (x :: xs)`
along the actual seek using `DetPhases.reach`. The start state realizes
its seek with the stored shape, and the stored stop proves that all
previous iterates are live. At the stopped configuration use the
physical root hit of the receipt, together with its preserved frame.
`Predicts.emit` identifies the offered answer with `f x` and supplies
`A` for the exact returned heap, phase `.seek`, ledger `L₀`, and tail
`xs`. For an absent physical head or an absent ideal head, the compared
prefixes are empty. For a final physical head they agree at the first
answer. For a resumption prepend the equal head to the inductive
comparison of the two remaining lists. The resulting identity is

```text
(offers.map physicalAnswer).take indices.length =
  (indices.map idealAnswer).take offers.length.
```

A catalogue can initialize `Walk` at the actual zero-heap seek, before
the first descent. Shift `board_initial` back to active frame one. The
board tracks justify the shift because they depend on the frames and
their list contents. `Need` is vacuous at active frame one since every
ancestor index is at most one. Apply the same root demand at ordinal
zero as `Walk.initial`. Therefore a catalogue and its root read proof
supply this common-prefix identity for a prefix of the full root order.
When the ideal list is the priced prefix and the physical report passed,
the identity is exactly the input to `tries_eq_of_priced_hit`.

The catalogue and root read proof remain inputs. In particular their
construction on a refined signing cylinder must relate its initialized
variables to the actual builder and seek. The prefix identity above
uses the physical oracle only through its proven native calls and the
predictor along those calls.
