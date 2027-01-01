# Paired waiting ancestors and suspended rows

Use immutable starts A, shared lengths c and the two current
states. For internal i a resting frame has one of two forms.

* Both sides satisfy Waiting at the same n.
* i > 1, Drawn c i n, k ≤ count n and both STEP words
  read n. Both cursors read w (A (peer i n) + 32*k).
  Include k = count n. No occupied-record premise is valid
  at this endpoint. Layout.address uses a weak inequality
  and supplies the exact partner pointer even at the end.

At a seek take all internal frames resting. At a fresh draw
or during a scan omit just the active parent. A root scan
uses the separate bucket invariant, so the second form never
needs a root interpretation. At allocation all frames have
the first form with n = 0.

Index the ancestor proof by the current node. Root is the
empty proof. From a proof at i, 1 ≤ i < N, Waiting at the
same n, and i = 1 or left END < LIMIT, extend to source i n.
Right room follows from paired END and LIMIT. Record room
here since descending into a child at capacity is legal,
but returning to a full nonroot parent would invalidate the
next matched insertion. The index increases strictly.

For transport at an internal frame retain its two packed
dwords at frame+24, left END and LIMIT, and both child
counts. No register requirement is appropriate while the
machine is between phases. These equalities transport both
forms and a waiting ancestor. In particular the suspended
cursor expression is independent of the current registers.
Reconstruct the actual row using Active.row only at use.

During a scan of i the other packed dwords survive and counts
are unchanged. An exhausted scan replaces the omitted entry
by Waiting n+1 via Drawn.advance. A hit followed by insertion
replaces it by the second form at k+r+1, using the restored
row and saved cursor. During an insertion at j = source i n,
only c j changes, and only i can have j as a child. The new
state omits i, while j, if internal, uses its restored row.
For a tip j no such entry is required. Pair Waiting.fulfilled
with the unchanged packed words of i to start a fresh scan
at k = 0. A zero cursor also survives, as required for the
first root lookup.

To move an ancestor proof at i it suffices to transport every
internal frame below i in numerical index. On descending
apply the extension rule. On supplying pop the final extension
first. Its parent is uniquely j/2. A change at j leaves every
index below that parent untouched, including both child counts
since 2*l+1 < j for l < j/2. Thus the remaining proof moves
unchanged. No recursive predicate on register snapshots or
replay of previous sibling searches is needed.
