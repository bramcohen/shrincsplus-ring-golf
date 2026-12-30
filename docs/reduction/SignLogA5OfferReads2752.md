# Recovering the opening from occupied rows

Take Live.Book at the callback and carry one more invariant on the
left. At every occupied record its two payload words encode a value
below 131 times 2^120. Transfer the bound to the right by common
payloads and equal START. It holds on the empty heap, survives a
cursor change, and extends at a tip. For the last claim an old
payload in another row survives by Layout.apart. In the changed
row its two words avoid the new record, the frame and every older
flag word, since an earlier match is at a stride of 32. Use
Result.frame and search_found. The appended payload has the required
bound by Cached.Root.value_lt. For a join require the analogous
bound on its new payload.

Neither the mere type Entry nor membership in an arbitrary occupied
row establishes the depth of an offer. A pointer to a tip at the
first pair would cause a second descent into the half cache. Require
each endpoint to be occupied at index 2 or 3. This is the depth-one
evidence needed in addition to Roots. Use the same argument at each
lane. No choice of lottery outcome is needed.

Let K be the path profile, D=OwnerPath.top(owner K), H=2^(D+1).
The three height cases give exactly the installed owner count H.
For depth i of follow, prove that each pointer belongs to an
occupied row j with

    2^(i+1) ≤ j < 2*2^(i+1).

The endpoints start the induction at zero. For i<D, twice the
lower endpoint of this interval is ≤H, hence j<H. Select either
record by the prescribed bit. Both packed links name occupied slots
in rows 2j and 2j+1 by Cell.child. Alignment identifies getWord32 at
+16 and +20 with the two halves of getMem at +16. Doubling the
interval gives the claim at i+1. Thus at observed bit k≤D both
pointers are occupied at depth D-k. The range and alignment give
Linked. The extra value invariant gives Siblings at each q≤D using
k=D-q. At k=0 the chosen pointer is in [H,2H), a tip.

The tip view changes only x17. Its half links read precisely the
two certified +16 and +20 fields. Both name live halves. For either
selected half, its two quarter links name live quarters by the
cache payload. Every such address is InMenu by its slot number.
The sibling half and sibling quarter therefore have bounded marks
by Payload.marks, and the selected quarter has nonce below five
by Payload.nonce. These projections supply MenuLinks and menuBounds
and finish OfferReads on both sides. In particular the reads do
not depend on unallocated records or on agreement of the two whole
memories.
