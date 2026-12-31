# The earlier issue in the marked history

Use NoncePriorRelease2752 at e4b11afe7. In the namespace of
Uniform2752NoncePrefix fix a visit witness a at p for trial v, with
a.old.P = v.P, and a.old.First j p for a.stop ≤ j. Assume only the
forward kept implication off p from SignedRow.markedTransfer.
For t < a.stop and an old Ask with history es, the following is the
information available at any successful event in es.

```lean
structure EarlierIssue {v : Trial Empty} {p : P} {D : Finset Query} {C : Type}
    (a : VisitWitness v D C p) (t : ℕ) (m : Message)
    (z : Signature CappedWriter.size) : Prop where
  reached : ∃ i < t, signingAt a.old i m ∧ a.old.Agree i ∧ a.old.Active i
  old : evalWithAnswerFn a.old.h (programs .sign (a.old.sk,m)) = some z
  target : evalWithAnswerFn v.h (programs .sign (v.sk,m)) = some z
  kept : a.old.kept (a.old.place m z)
  live : v.kept (v.place m z)
  away : a.old.place m z ≠ p
  place : a.old.place m z = v.place m z
  ticket : issuedKey a.old m z = issuedKey v m z
```

**Proof.** Rewrite the history by the Ask node. Apply first_issue
at horizon t on the old trial with the agreement component of First
restricted to this horizon. Retain i, the node and the output. The
earlier-sign clause of First gives activity at i. Hence the same node
has a kept output, which equals z by the evaluation equation. The
marked place is unkept by unkept, giving the inequality of places.
Project agreement and the node to the real session at i to get
signingAt. Now a.earlier applies. On that query list a.hashEq gives
the equality required by covered. Rewrite the resulting evaluation
by a.seed to obtain the target output. Transfer retention by the
forward implication and samePlace. The salt is extracted from z on
both sides. At its message query the unframed calculation in
samePlace gives equality before applying the place map, thus also
after taking the second ticket component.

The old event does not by itself supply a reached sign node in the
target service. In particular any physical comparison needed for
the target output must work under the transferred evaluation and
retention alone. The later witness for the mark is never used to
authorize a grant before t.

## Per-query consumption

Fix two relations L and R of type
`Message → Signature CappedWriter.size → Query → Prop` for the
selected old and target rows before varying the time of the ask.
They describe the two frozen per-issue grants of NoncePriorRelease2752.
At an actual ask before the stop, for a chain query q, require

```lean
(oldBit = true ↔ ∃ m z, Event.issue m (some z) ∈ es ∧ L m z q) ∧
(newBit = true ↔ ∃ m z, Event.issue m (some z) ∈ es ∧ R m z q) ∧
(∀ m z, Event.issue m (some z) ∈ es → EarlierIssue a t m z →
  (L m z q ↔ R m z q))
```

Here oldBit and newBit are the two availability values at es and q.
Both descriptions use the old history. For the forward direction
unpack the old existential. The preceding proof supplies EarlierIssue,
so the very same member of es satisfies R. Reverse the argument
starting from a witness for the new bit. Boolean extensionality
finishes even if es contains no successful issues. The physical
content of the last premise is precisely equality of membership
at q from the paired cuts, not equality of the full grant tables.

For the application, project j, the stop bound and First from
AtSource. Use SourceRow.old for the point equality and the forward
retention from markedTransfer at the same source row. This does
not require a target sign node. The two grant descriptions and
the per-contribution physical comparison remain producer inputs.
