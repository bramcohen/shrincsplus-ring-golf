# R.14.1 — preserve the free set without preserving cache replies

## Approach and estimate

Replace step L6 of ReaderColumnRepair2752 with a comparison after
erasing answer words. This works even for the member-dependent
readOne in that note. Keep its corrected physical witness for allRows.
Exact source comparisons at a26965a5ae (Nonce) and 0e4062905 (gate
definitions). Estimated probability charge zero.

## Statement

Fix a column, a signing input and a row t. Write A for the original
ordered plan mask and g for the ordinary hash after overlay at A.
Take a row v with this ordinary hash, the same raw table and seed.
Require equality of the four raw input predicates recorded, examined,
keep and fixed before pinnedRow. For example take these as functions
of the preserved raw and seed data. This requirement does not extend
to the raw signing fields, hidden data, release or one and two.
For offerInputs the resulting ordered plan has the same mask at v.
By winnerMask this also holds after winner installation. The proof
below starts with t alone and applies to v once the decoded slot is
transported. It does not use mask stability to obtain that slot.

## Work before choosing the new slot

Apply overlayScan and overlayCarry to the original ordered plan.
Ordinary hashes agree off A in D by overlay. The scan result,
keptScan, scheduled packet map, normalized fallback pair and packet
key agree. To identify the chainPacket used in MenuSource.build,
apply UpperWalk.recover to each undo using undoPlaced, exactly as
in NonceBuilderSchedule.scheduled. The results are the two
UpperWalk.packet maps compared by overlayScan. For the carry used
in the posterior, identify normalized on each side with normalized
on its own cleaned shifted splice by the scan footprint proof of
ReaderKernelAudit2752 §5.3. This uses preservation at the actual
top reads, without assuming equality of cleanTab on the overlay.

Use PointOwner.offersOffMask with X = pointAt d f t, raw from t,
pointAt_offers, pointAt_fits and the attached original gate.
The point construction evaluates both hashes with **the old one and
two functions**. This proves equality of the resulting requests,
table and quarter predicate at g and h before there is a new member.
Alternatively after obtaining v use orderedOffMask with equal starts
and higher predicates from overlayCarry, then PresentEq.cache_eq
with the same two functions on each side.

## Erase the obsolete words

It remains to change those two functions at g to the ones at v.
Hold the ordered table and vector at g fixed. By Ordered.cache
(NonceOrderedRequests), success, labels, chosen, unary indices and
binary index pairs are independent of both functions. Hence active,
live, valid, selected, value, excluded and source agree by
ReaderPhysicalSupplier. The ordered quarter exam uses active, the
table, present ranks and zeros only. The inactive extraRecorded uses
only active. Thus pinnedRow and scanInput have equal resulting
recorded, examined, keep and fixed predicates.

At a slot s map Cache.one s to its first component. By map_map
the result is exactly unary s. For Cache.pair project to the pair
of indices. It gives binary s t when both selected options are
present and the empty list otherwise. In particular the two
projections agree as lists, with order and multiplicity. Mapping
to source lists in Examined.singles and pairs preserves this equality.
Split on Physical.kind. In the none case there are no candidates.
In the other two cases the lists of first components coincide by
the corresponding projection. MData.Match tests only the first
component via srcVal and ops. Installed.paint preserves that
component even though it can replace the answer with a new hash
word. Thus the existential MData.Presc agrees in both directions
by List.mem_map. No equality of painted answers is required.

## Recover exactly the mask

Use a smaller projection than NonceFamilyColumns.project. Retain
only C, decode and Presc. Define chooseCell on these three fields
by the identical existential and Classical.choose in gateAt.
Unfolding shows FreeGate is a function of this projection alone.
Equality of projections transports even the dependent chosen index.
Merely showing the same number of decodes would not suffice.

* Q has the common isQuarter decode. Its zeros locators are fixed.
  The U labels agree by the nonseed packet argument in
  ReaderColumnRepair2752 L2. For the unmasked ordinary hashes apply
  labels_eq directly on those same off-mask packets. The active and
  examined identities give pnonce and hence Presc.
* M decodes by kind and ring encoding alone. Use the source-list
  proof above for Presc.
* R.cells is recordedCell, determined by ownerBlock and the two
  preceding decodes. Its prescription is recorded.
* Upper cells use actualUpper of keep. Chain status uses cls.
  Its prescription tests q = chainPacket q on chains and fixed
  elsewhere. Use the packet comparison above.

For recorded and upper first rewrite the equal cell finsets before
comparing their subtype decoders. Extensionality and proof
irrelevance then suffice. Apply mem_N1. Deep kind and deepAt use
the common siteOK, with gen determined by U. Hence FreeDeep and
Ndeep also agree. Union and filtering by the same non-genuine test
give identical Nfree, as claimed. No equality of the two full
fixed tables has been used.

## Remaining boundary

For the posterior transfer, protect the inverse-permuted focused
reads as in ReaderFocusedTransport2752 or prove the same decisions
directly. With those decisions, the carry comparison above and
message agreement, use ker_same at the chosen value and fiberEquiv
to obtain v with the required seed. The mask proof then applies.
It is also applicable to the source of ReaderDecoderMask2752 since
the accepted field is outside all three projected family fields.
The outstanding gap is actual focused decision stability, especially
for a clear owner whose focused start or touched set is not identified
by the paid offer comparison. The concrete source must also supply
the four stable input predicates while meeting its other requirements.
Thus this repairs the whole-cache inference and top carry comparison,
without claiming an unconditional ColumnLaw.
