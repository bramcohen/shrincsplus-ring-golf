# Identifying the root callback packet

In Alias29.U2752.LogHeap.Logical.Upper, with the order and installed
names open, the remaining physical assertion from SignLogUpperCatalog2752
is the following statement.

```lean
theorem request_read {A : Word → Prop} {old decoded o : MachineState}
    {p : Place} {n b : ℕ} (req : Request A old decoded (basePlace p l) n b l o)
    (I : Inputs) (h : Hash) :
    ReadsRoot l I h o (InstalledRows.replies (rowIndex l) p h)
```

Suppose t realizes a RootHit and preserves o. Write j = H.pa 1,
u = H.dr 1, k = STEP(1)/2, r = recAddr l j i. The supplied partner
index i is within the current list. RootHit.partner names an address
y of the tagged list whose link gives the same 32-bit cursor as r+28.
By tagged_link, y+28 is unchanged by truncation then zero extension
and its truncation is nonzero. The same extension equality holds for
r+28 by rec_off and lists_fit since i is below capacity. Consequently
y+28 = r+28 and cancellation gives y = r. This argument only needs
the bounds on i. It does not assume its tag.

In particular CUR(1) is nonzero. Shape.drawn then gives k+1 records
in u. Both u and j are 2 or 3 and are within the heap. Realizes.recs
therefore gives RecAt for the two logical slots. RootHit.partner now
puts exactly these addresses in registers 17 and 18, reversing them
when STEP is odd. This is precisely orient in rootPair. For any
record z, valOf z is the natural sum of the two limbs with the high
limb weighted by 2^64. Reduction modulo 2^64 and division by 2^64
return the original words by their bounds. Hence RecAt.lo and .hi
provide all four equations in OfferWire.Limbs.

Every Fields address is below 0x2000 and distinct from 0x18f8.
Preserved and req.fields thus transport the decoded fields to t.
Use OfferWire.fields with req.coords. OfferWire.lower gives equality
with the packet at rowIndex l for the original p, using the fact
that the register fields came from basePlace p l. Applying h to that
equality gives request_read. The hash here may already be projected.
The only assumptions on h are the ones in the supplied realization.

For integration take the same Request, the saved carry equality and
a list of length at most credit l. If each lead and completed builder
has a Source and Catalog and this list is a prefix of its packed
root discoveries, apply Catalog.start with request_read and then
orderedAfter_of_predicts with req.base. This closes OrderedAfter for
that Request.
