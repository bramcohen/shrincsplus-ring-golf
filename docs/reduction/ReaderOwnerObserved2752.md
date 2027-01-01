# Read the siblings at the receipt

W21.181 at 636c4e551 follows AuditReaderTicket2752 at bbab84d69
on TicketPaths. For each fixed profile K, row R, j ≤ top (owner K)
and side b, prove

~~~lean
∃ w : List Bool, w.length = top (owner K)+1-j ∧
  ∀ s, ptr s w = edge (observed K R s j) b
~~~

Induct on top (owner K)-j. At the top take [b]. For a step
apply the previous level to the bit selecting chosen R (j+1).
Append b and use observed_next. The lists are independent of
the state because the choice uses only R and j.

For same : l.Shared r and e : TreeEq (D l.x) l.v r.v prove
l.ownNode q = r.ownNode q for q ≤ D l.x. Align the profile and
row via same.place and same.row. Use the list for the sibling bit
at j = D l.x-q. Apply ReturnedOffer.ownerTrees to both sides,
then compose with e to get TreeEq on the two return states.
The list reaches the same pointer before and after each callback.
Its return words at offsets 0,8 are exactly the two components
of ownerNode. The same list lemma with the chosen bit at j = 0
also compares the tip and its pair of half addresses.
