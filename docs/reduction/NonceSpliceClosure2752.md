# Additional caller changes for the direct nonce route

At 16bdc0301 a deletion of the sixteen files alone leaves references
to MenuRows, readSource, signedPopulation, GrantData, grantSource,
PoolBounds and poolPopulation even after N10. N11 repairs these in
the proposed submission, conditionally saving 4000 B beyond N10
in G3.3, 0 μG, no seconds credited, medium integration risk. No
change to the S balance. These edits concern the direct normalized
route only.

## Counted cuts

| Uniform2752Nonce suffix | Inclusive lines | B |
|---|---|---:|
| CacheLocal | 40–58, 83–102, 105 | 1999 |
| Supplier | 94–100, 102 | 367 |
| PoolComplete | 56–67, 72 | 906 |
| PoolFields | 72–75, 84–104, 106 | 1061 |

Count source UTF-8 including LF. These ranges are outside the
shared N9 openings and closings. Each print removed belongs to a
removed declaration. Reserve 333 of the 4333 B for the short
substitutions below, leaving 636086 B, 111798 B over allocation.
The substantial replacement proofs still consume the eight
allowances of NonceDirectBudget. Recount any overflow.

The first two cuts remove chooseObserved, menuOfCache and
menusOfSupplier. Their global reconstruction via MenuRows is
unused. Keep cacheMenu, CacheLocal and cacheOfSupplier. For the
pair requested by the grid apply ev.agree in both orders as in
NonceSplice, using the actual base equality and the symmetric
away relation. This only requires the marked pair. With no usable
site the pair domain is empty, so no default usable row is needed.

In PoolComplete retain roomOfColumn. Apply poolReadout directly
to the new room witness and eliminate its Nonempty readout in
the final proposition. The same witness supplies the scan and
prior calls and the direct grid. This drops completePopulation
with its old PoolBounds conclusion. Replace signedPopulation
in inactivePopulation by runPopulation on that grid, as detailed
in NonceSplice. In PoolFields retain memberTape and the raw and
tape rewrites needed for the direct fields. Drop TraceReady and
poolFields, which construct the old GrantData. This does not
remove the obligation to compare the two normalized inputs.

## Substitutions and external caller

* Define poolRows by sourceRows applied to the new direct member
  source and hb. The old expression applies the deleted grantSource.
  Keep a parameter for every input on which normalization depends.
  Carry that change through scopedRows, scopedPlan and scanRows.
  In scanOptional use the same held query in both disjunctions
  after normalizing. Check the new embedding of the disjunct
  explicitly. The old proof by injection need not be definitional.
  ReturnPrior also mentions scanRows, so either retain its fields
  for that alternate route or exclude the unused specialization
  from the direct package. Take no byte credit for that exclusion.
* Keep examinedVisits. At the old examinedSource expression unfold
  readSource once to obtain
  `vectorSource (examinedInput input) (fun t => (examinedReads input t).requests)`.
  This is the old definitional equality, without LiveSource. In
  the normalized visit proof reuse the quarter coverage argument
  on the new columns. Do not equate the two cache types by fiat.
* In ReaderPhysicalControlReplay2752 the second SignedRow block
  (89–155, 3542 B) mentions readSource and LiveData. In the direct
  package omit that specialization, TraceData and TraceData.live,
  keeping controlReplay. Its explicit old consumer GrantSource is
  already removed. This is outside the nonce inventory and earns
  zero credit here. If another reader needs it, keep the old
  readSource and LiveData definitions with that caller and reprice.

This is a lexical caller audit and a proposed proof route.
Only queue verification of the retained definitions and actual
replacement suppliers can establish closure.
