# Stable records from an adaptive prefix

Fix basis b. Use two scans on the whole domain D, allowing repeats.
The setup scan has M slots, independently of the public N-slot budget.
The second scan may use the setup record. In either scan, equality
of the answers at all strictly earlier requested cells on the first
input must give the same next request. A silent step is allowed.

Let U(b,f) be the union of the cells requested by the setup scan on f.
Agreement with f on U implies the same setup requests at each slot,
directly by scan stability, hence the same U. Select F(U) as the tree
cells of D outside U. Store the record (b,U,m) where m(q)=0 on F(U)
and m(q)=f(q) elsewhere. Changing f on F(U) preserves U and m, since
it preserves every setup read. This proves Profile.stable. In particular
setup addresses may be adaptive. The setup state can be recomputed
on m. A prescribed rule and second scan can be arbitrary functions
of this record provided each resulting second scan is stable.

For a fixed record e, fill m at F(U) with x by PM.replaceAt.
At a selected cell the result is x, and off the selected cells it is m.
For the actual record of f and tuple x restricted from f this gives f
by function extensionality. Project each request of the second scan to
its unique preimage under treeCells if one exists. Otherwise return none.
Agreement on prior projected answers implies agreement on all prior
full requests by splitting on membership in the image. This gives a
TableScan on F(U), hence a TableTrace by first filtering.

On the actual record the projected scan asks c at i exactly when the
full scan asks its image at i. A first full occurrence of a selected
cell is therefore a first projected occurrence, with the same answer.
This gives the read witnesses for Records.Exception without assuming
that every off-record address is prescribed. Conversely every surviving
projected read has that same first occurrence in the full scan.

These statements require a setup and public scan with the stated
nonanticipation property. They do not say that an arbitrary release
policy or fixed transcript admits such a decomposition.
