# Recovering the selected owner root

In the context of OwnerView.compared the target OwnerView.rowsStart is

```lean
∃ A M : Table, ∃ rows : Rows x.h r.a r.wire A M,
  PathMerge.parent (x.h (Verifier.OwnerRoot.request
    (payloadAt r.a (rowPair r.a A M 0) (rowFit (r := r) rows)))) = r.nodes 0 0
```

Take the history, ordinary rows and front from the same origins witness.
The selected slot at the owner pair is aligned to eight and its first
32 bytes lie in memory by the heap span bound. Thus childrenAt identifies
the two field reads with Lower.children. Apply tipSite and open TipRead.
Write S for the entry and Z for the query state. The entry owner field is
(count + rowIndex) − count. OrdinaryRows.read identifies rowIndex with
Forward.seed, definitionally the value of OwnerRoot.site, so it is below
64 and survives conversion to a word.

Apply RootQuery.live separately at indices zero and one. The two owner
indices have value rowIndex by the preceding bound. Transport each pointer
along the corresponding projection of the children equality. This proves
HalfCells and gives equality of the three loaded limbs between Z and the
retained state at each pointer. History.labels now computes the ordered
pair. Choose rows by rowsExist and use Rows.labels to identify row zero
with that same pair. Transport the fit proof along the pair equality
before expanding the payload, so each encoded label uses its own bound.

For each label RootWords.to_words recovers the three input limbs. Applying
the constructor for a ring sibling label to them gives the ofField value.
Compare the cached and verifier queries by blockEq. Word zero agrees by
distributing shift by 40 across OR, composing shifts 1 and 40, and
commuting the two shifted limbs. Equivalently split both high limbs into
zero and one using their fit bounds. Word one uses RootQuery.pos, the
entry position from OfferAt and ownerLocation. The site equality above
and bv_or_shift_eq_add give the typed index because position fits below
bit 48. Words two through five follow from the loaded limb equalities,
and the final two words vanish. Apply the same oracle and parent function
to this equality. The reversed packCell equality of TipRead closes the
goal since the retained node at depth zero and side zero is that cell.
