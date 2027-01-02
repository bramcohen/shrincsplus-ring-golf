# Join owner trees through one right endpoint

W21.188 at 400a12d8b uses the common right endpoint of
NonceOwnerBank2752 and the six-word observation of AuditReaderTicket2752
at bbab84d69. Hold the right seek b and hash q fixed. For each
receipt take Live.SuccessAt x a b i j at its actual i with a
Typed j and a prefix to j from b at q. Then

~~~lean
TreeEq (D l.x) l.v r.v ∧
  Stores.OwnerOffer.query l.v = Stores.OwnerOffer.query r.v
~~~

Use typedUnique on the two right prefixes to identify j. Each
pre-offer tree agrees with the actual i by ReturnedOffer.ownerTrees
and i agrees with j by PairedHit.ownerTrees. Align D by
Shared.place then compose through j. For query compare the words
functions by extensionality. The two one-bit paths give offsets
0 and 8 of x17 and x18, hence words 2 through 5. Use OfferAt
from each receipt front via held.left and Shared.place to equate
tag and position at indices 0 and 1. Every other word is zero.
The same proof of uniqueness applies to ModelRun for one paid
record by projecting both prefixes at its model start. The right
typing requirement remains explicit in the mixed interface.
