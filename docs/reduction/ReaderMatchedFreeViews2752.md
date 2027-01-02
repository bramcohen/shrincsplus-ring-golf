# The matched replay preserves a free ask and its visible key

This is the free-position part of PR #671. Fix a paid copy c,
selected leaf, game and full atom with the same hypotheses as
row7FeeSnap_of_matched_ask. At suffix index j we have exactly

    leaf.physical.walkViews pg a g u j =
      observe (session c.lookup leaf.desk.panel.back (c.path j.val).1,
               (c.path j.val).2).

The opening, digest and tape identities rewrite its service to
c.target of the desk. The tree identity and Copy.run_eq_on then
identify the entire ordinary run at j. The outer observe and
session are retained. The index is j.val, with no length-four
shift in the path.

If this path is an ask r with ordinary history es, the replayed
snapshot is the same ask with the extended history from session.
Thus its row-7 fee test is equivalent to

    frame r = none ∧ (r = padding ∨ cached r es = none).

Split on padding. At a nonpadding address use cache_short for
the same cache result, while the padding branch needs no cache
equality. This equivalence implies the original charged-view
lemma, whose entry point still takes forward hypotheses.

At the same ask the row-7 free test is equivalent to

    frame r = none ∧ r ≠ padding ∧ cached r es = none ∧ ¬ Form r.

For padding both sides are false. Otherwise cache_short identifies
the only cache test. Moreover the visible snapshot key, regardless
of whether the ask is free, is (c.entries es,r). Apply
Panel.strip_history and unpack_record to remove the four extended
entries and recover the annotated history, keeping any absent
signatures.

These identities identify the key for the allocation and give
the exact free test for an ordinary ask. The observed answer
along the joined tape is transferred separately by joinTape_tail.
