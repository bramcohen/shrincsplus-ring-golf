# Tag decoding on the live matched population

The tag decoder used by the visible opening and ordinary word arguments can
be restricted to rows where the fresh eligibility bit is true. The installed
population already drops the proposal on rows where this bit is false.
Requiring an exact decoded record there adds a condition that no paid copy
uses.

## Transport the live bit

Fix the existing data `F T a D Q R' fresh' same'` and a
`Member F T a D (Tp (min 4 (Q - 2)) × R')` called `u`. Let
`v = (stripPrefix T a D Q R' u.val).1`. The old eligibility predicate is
`usable (F (T.key e.1.1))`. The prefix equivalence changes only the final
product of the row, so `u.property` also witnesses old eligibility of `v`.

By `liftedPerm2752_row`, the definition of `freshAtMember u` gives
`matchedPerm2752 F T a D R' fresh' same' v`. Apply
`matchedPerm2752_fresh_live` to the old member with value `v`. The exact
conclusion is `fresh' (freshAtMember F T a D Q R' fresh' same' u) = true`.

## Use the restricted decoder

For the existing labels, dummy words, selector and records, write
`LiveTagDecode` for
`∀ y, fresh' y = true → tags (label y) = freshTag T a D R' dummy selector y`.
This is enough in each of the following observers.

- `matched_alignment_live` applies the decoder at the transported row for
  the paid member. The reserved suffix tape has no role in decoding. The
  raw and coin identities are the same lifted permutation identities.
- `matched_hash_unframed_live` applies it at both transported rows.
  Equality of the labels gives equality of their spliced tables. The
  coordinate of an unframed query is outside the splice domain, so the
  ordinary answers agree. `matchedWords_of_gate_headers_live` uses this
  equality at the same two reached members as the unrestricted argument.
- `matched_tag_opening_live` and `matched_tag_projection_live` consume the
  restricted alignment with the existing `matched_observed` supplier.
  Their conclusions retain the same key, tree, lookup and projection data.

The unrestricted interfaces follow using the adapter `fun y _ => decode y`.
The installed construction still has to supply a present proposal and its
decoded record on each fresh live row. This argument supplies the required
domain restriction and the exact live bit at each use.
