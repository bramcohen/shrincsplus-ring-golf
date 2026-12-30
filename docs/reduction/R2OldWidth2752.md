# Which width bounds the requests?

At main `0bc29f3e1`, [ShortLists](ReaderShortListsLog2752.md) Definition 2.1
and worker 17's `flagged` at `29014e53f` are different tests. The old-square
claim holds for Definition 2.1 through the priced offers. It is **false**
for the complement of `flagged`, even for HT0. The latter test still
suffices for the order argument. No additional event has to be priced.

The machine below is `SignerLog.sub` of the latter commit. I unpacked the
8006 little-endian words in SignLogCode2752 and checked SHA-256
`eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3`.
The earlier SignLogImage2752 on this note's base lacks these Full jumps.

## What is already proved in source

* R2Enlarged and R2Price charge failure of Root.Good or overflow
  on either raw child, using the coupling and old shortage **upper bound**.
  In SignLogCapNondraw2752, TreeModel.joinNode evaluates the children,
  scans to stopStep, takes newCap, hashes and requires Nodup and length
  at least oldCap. Its oldShort tests a deficit on that same scan.
  A deficit there implies a deficit on the smaller square. The converse
  does not follow. Root.Good tests the old square only at the root.
* SignLogOrders2752 Root.priced and R2Lists2752.readerLists_order give
  equality with the first priced draws on that root square. R2Payload
  reindexes by toSigner.symm. Neither equality concerns a grandchild
  cursor. For HT, R3uLive2752.machineLive uses model_no_miss under Loaded
  and a witness fullBlock and PaidMiss for each zero. This is conditional
  on the actual row and query correspondence. See [the audit](AuditW17Batch2_2752.md)
  §§4–7 and [the coupling audit](AuditR2_2752.md).
* The argument below needs a concrete recursive tree with the installed
  packet functions, not merely a value of the abstract TreeModel type.

## HT0 counterexample to the enlarged interpretation

A miniature join has old child width one and new width two. Left tags
[1,0] and right tags [0,0] give no old match and a match on the very next
strip. Here is the same phenomenon with the actual widths. Use a fixed
HT0 input and assign the nondraw answers bottom up. In each subtree
strictly below depth two give every sibling pair of lists constant
matching tags, with distinct retained values within each list. Each
square supplies the next cap by the widths in Uniform2752JoinTails
(8² = 64, then 74, 129, 293, 448, 1214, 2540, each at most the
preceding square). The two depth-two outputs under **each** root child
are assigned as follows, modulo 512.

* Right has 2540 zeros as tags.
* Left starts with four zeros, then 2426 ones, then a zero at index
  2430. Give all remaining entries tag one.

For instance use 512j plus tag at index j. Equal tags never require
equal values. Each old square has 4 × 2430 = 9720 matches, short of
10611. Each enlarged square has 5 × 2540 = 12700, enough for 11800.
Give each root child output j the retained value j (zero based).
These assignments are consistent since tip nonces distinguish requests,
site headers separate nodes and distinct ordered child pairs distinguish
join packets at a node. The values fit the retained limbs. Unspecified
answers may be arbitrary.

Each root tag occurs at most 96 times per side. At width n = 124q+r,
the root square gives 124q²+r(2q+1) pairs. At 9720 and 10611 the
counts are 761952 and 908041 respectively, straddling 898520. Hence
the row is unflagged. Even if all old-square hits have been consumed,
the priced stream needs another root-child record. Producing it
requires index 2430 at depth two. This is a demand counterexample,
independent of any claim that a particular judge runs to exhaustion.
To observe the crossing before acceptance one can choose skip replies
on the preceding draw packets (outside the gate). These packets are
separate from the nondraw packets.

## A single traversal lemma for both tests

Fix installed fresh search state, including cleared heads and owner
validity flags, the actual tip inputs, tree, position, nondraw replies
and the first-pass controls of [Traversal](SignLogAtRequestTraversal2752.md).
Use its seek, append, menu and callback transitions. Callbacks either
terminate or return through the stated resume contract. An unconditional
claim to *emit* all priced offers would fail on acceptance of the first.
The conclusion concerns every reached offer up to and including the
priced count B, with progress to the next one whenever continuation is
required. The counts below are zero-based request indices. After the
last legal insertion END can equal LIMIT.

Give each nonroot node v a list A(v) of length r(v) at most installed
capacity C(v). Require Nodup per list, the specified indexed tip values,
and at most 256 records of any one root tag on either root child.
For children L,R put
`s = min (2*r(L)) (2*r(R)+1)`. Require every nonroot join list to be
the mapped first r(v) hits of disc through s strips, with at least r(v)
hits available. At the root take B hits through the first 2m strips,
where m is the old root-child width and both lengths are at least m.
Then no seek for a new record at v uses index ≥ r(v), no Full, bucket
failure or twin occurs, and the offers are exactly the corresponding
prefix in order, including the left/right order of operands.

**Instantiation.** For Definition 2.1 use r = oldCap everywhere. For
unflagged use the actual successful evalPhys lengths, descending through
the concrete join constructors. Failure of either child would propagate
none and hence zero root draws, impossible since B is positive.
Nonoverflow is tested on raw lists. The rootFromRaw truncation keeps
at least m entries on each side since s ≥ 2m. Root.square removes
that truncation for the first 2m strips. Only in the first instantiation
can the internal index conclusion be specialized to oldCap in general.

**Proof.** Maintain the following invariant even for suspended frames.
The committed slots at v are A(v).take n, in allocated order with
END = START + 32n and LIMIT = START + 32C(v). Record payloads and
child addresses witness their producing hits. Before strip t = 2j+b
the child counts are (j+b,j), b in {0,1}. A waiting frame has requested
just the supplier at index j. In the scanning phase that supplier has
returned, the opposite length is j+b, and the cursor separates exactly
the consumed and remaining partners of this strip. The emitted count
equals the hits of earlier strips plus hits consumed in this strip.
Initialize with empty lists and zero STEP and CUR. Use installed
addresses throughout, including the HT1 shallow leaf permutation.

Prove service of one more requested output by induction on subtree
height. At a join with n below its target, the disc suffix still
contains a hit. Advance to the first such hit by induction on remaining
strips and, within a strip, remaining partners. Empty strips count as
progress. For a fresh strip t < s, even t implies j < r(L), odd t
implies j < r(R). This uses the +1 on the right bound, allowing a
final left strip when the right list is exhausted. Invoke the height
hypothesis once. On resumption inside a strip do **not** request a
supplier again. Exhaustion clears CUR and increments STEP, giving
the next counts. This also proves termination of each demand without
assuming that a lazy child ever materializes its unused suffix.

At each such descent n < r(v) ≤ C(v), so the seek test cannot take
Full. I checked word 0x22c0006f at 0x3bd0, 0x46e4, 0x51e8, 0x79f0,
0x81d4 and 0x8a38. These jump directly to Miss. The argument never
uses a second pass. At ordinary seeks words 38–43 advance the peer
pointer by 32 before suspending on equality. At words 44–50 parity
orders the two operands, so the next hash is precisely the reference
hash. Nodup excludes equality with any earlier committed record of
this node, preserving x26 = 0. Append advances END once. The same
reasoning applies to a tip insertion.

At the root use the stronger invariant that, from the head at LIMIT
+ 4a, the successive links at slot + 28 enumerate exactly the committed
subsequence of tag a in increasing index order. Init at 0x3be8
establishes this for all 128 heads. For a pending insertion of tag a
there are at most 255 earlier members since the pending member itself
belongs to A. Append at 0x3c54 follows these unequal records with
x17 = 256 minus the number already compared. It reaches null with
positive credit, writes the pending address through that terminal
cell and leaves the new link null. No other chain changes. Scan at
0x3c18 begins at the peer head or the saved **link cell**, saves
q+28 on returning partner q, and reaches strip exhaustion on null.
The peer cannot grow during a suspended scan. Thus this is exactly
the stable tag filter of the ordinary scan. The +28 link is not a
veto flag. Callback restoration preserves the advanced cursor and
the live slots, so an offer cannot repeat on resumption.

For the height base HT tips use nonce n and the assigned triple.
HT0 reduces the first answer to 120 bits. HT1 and HT2 pass the full
first answer to the second packet before retaining 119 bits. For an
owner strengthen the induction by a shared partial map of live menu
slots. In the 8192-byte region for tip z, quarter slot
5(2b+e)+nonce and half slot 20+25b+k have stride 64, b,e < 2,
nonce < 5 and k < 25. The ranges 0–19 and 20–69 are disjoint and
70 × 64 ≤ 8192. A live +56 flag certifies the reference endpoint,
marks and nonce or child pointers. Require nothing of cold bodies.
A quarter miss computes the normalized degree-seven packet followed
by degrees six down to zero, storing before publishing readiness.
A half miss obtains its two quarters in table order by that same
rule, then computes its eight stages and publishes both pointers
and the endpoint. Hits read these certificates unchanged. Induction
on fills preserves every earlier certificate, including when a
later request reuses just one quarter. The half selectors fit since
616 ≤ 25², 274 ≤ 17² and 211 ≤ 15² with the installed square order.
The two selected endpoints yield the reference owner-root packet.
Disjoint regions and the callback frame condition preserve the map
under arbitrary pauses. This proves the height base and the lemma.

## From offers to issue

Use the actual carry and reply identification, including toSigner.symm.
With false exhaustion induct on the remaining B offers, keeping physical
credit at least the remaining length and PAD plus remaining refusals
equal to 14. Skip consumes only an offer. An unscreened gate hit also
consumes a refusal. False exhaustion excludes either terminal zero on
these branches, and passes to the suffix. A screened hit returns one
before another demand. This proves success on the same invocation,
incompatible with a completed zero by deterministic first exit.
For the enlarged HT route wire_success already transfers false exhaustion
to the full order. For owner use the fresh-cache zero-base invocation
and the actual installed carry. This argument consumes the R1 input
identification, the local machine transitions and judge specification.
It does not construct Loaded, the zero-to-PaidMiss witness, or the
owner installation from an arbitrary execution, and makes no assertion
about demands after offer B.

## Lean consumer audit and price

Source review at main `0bc29f3e1` and astra-w17-r2-indicators
`29014e53f`. The three core files SignLogOrders, SignLogCapNondraw
and SignLogCapDescendant agree across these revisions. All module
names below omit 2752. The rejected implication, even with the
quantifier restricted to the first B offers, is

    ¬ flagged M z → ∀ nonroot v, ∀ index j requested at v, j < oldCap v.

The replacement is j < length(A(v)) ≤ newCap(v), plus j < oldWidth
for immediate root children through B. For the **full** Root.order
only the first inequality chain is guaranteed. To see that the same
induction serves this longer list, replace the root strip bound 2m
by stopStep L R on the raw lists and B by the minimum of installed
credit and the number of hits through that stop. By rootOf_order_eq_stopped
this gives exactly Root.order, even when one side ends early. A
successful lost test stops at a hit in that list. No claim of progress
past the last hit is needed.

| Consumer on main and retained on the worker branch | Width fact actually used |
|---|---|
| SignLogOrders Root.square, draws_prefix, unique, size, priced, full and the two fromOrders adapters | Root square restriction, prefix monotonicity, Nodup and number of offers. No child machine state. |
| SignLogCapNondraw phys_spec, joinNode_mod_one_no_oldShort, joinNode_oldShort_owner, joinNode_fixed_short, old_transfer and old slot embeddings | Lower bound on successful lengths. A short actual scan is short on the contained old square. Embeddings index prospective slots. |
| Same file, joinNode_extraShort_owner, unchanged_extraShort_empty, rootOf_nodup, good_no_twins, rootOf_order_eq_stopped, ovf_transfer, extra_transfer, capEvents_owner/ht0/ht12 and capLocal/Reached_of_rootModel | Actual stopped lists, whole raw bucket test and separate enlarged deficit event. Equality of widths is used only where supplied. |
| SignLogCapDescendant unchanged_evalPhys_length, unaryStep_descendant, joinNode_descendant, halfStep_child_bounds, joinNode_halfStep_even/odd, joinNode_prefix_at_halfStep, joinNode_lazy_demand_decomp, good_descendants and not_ovf_prefix_bucket_le | Exact length requires oldCap = newCap. Otherwise the bounds are oldCap ≤ length ≤ newCap. The half-step lemmas use actual lengths. Bucket bounds pass to every prefix. |
| SignLogCapOrders Root.minimum, CapEvents, CapLocal, CapReached.priced, SignLogCapPriced and SignLogCapSlotCouple | Oold counts offers. Good gives the minimum. A separate deficit test handles extra offers when Ncap differs. Failure uses the full order. |

| Worker branch consumers | Width fact actually used |
|---|---|
| R2Indicators, R2Coupling, R2RootSlots old_width_eq, oldSlots, slot_label, prefix_transfer, rootCoupling and prefix_overflow_le | Fixed prospective root-child slots. Prefix overflow alone would not justify the whole enlarged order. R2Enlarged instead charges raw overflow. |
| SignLogOwnerFits/Recode/Shape and SignLogUpperShape/Trees, SignLogUpperRoot tracked_join, constants and root_upper, R2Models reader_owner_join/sides and R3uLive sides_ready/model_ready | Shape metadata and projection of short events onto fixed sites. No upper bound on a physical request by an old cap. |
| R2Enlarged fullCoupling and flagged_bound, R2Price upper_sharp, owner_sharp, reader_upper and reader_owner | In particular upper_sharp takes only Upper k E, even for an abstract sample space. Fixed.cover bounds that event. The application uses rootOldShortSlot via old_transfer, never the converse. |
| R2Lists unflagged_good, readerLists, readerLists_order, upperListsOfRoot, ownerListsOfRoot and R2Payload wireLists_order | Exactly the priced prefix. readerLists_order uses Root.size, unique and priced on the same enlarged root, with no equality to a recursively old evaluation. |
| R3uOrder wire_success, R3uStep stepFacts and R3uRows | False exhaustion on the priced prefix implies false lost on the full order by failed_take. The inactive case needs no traversal. |
| R3uStep LiveRow.completed and R3uLive machineLive | **Full stopped order**, not merely the priced prefix. completed takes Good, no raw overflow and false lost on order and excludes zero. machineLive supplies it via model_no_miss and the given zero witness. |
| SignLogUpperBandMixed model_lists, SignLogUpperRootLists root_lists, R3uMiss model_no_miss and catalog_no_miss, R3uExit installed_no_miss | good_descendants supplies the actual L,R. parts_root uses their successful evaluations. not_ovf_prefix_bucket_le protects every insertion. The final List.take_prefix embeds order into the catalog's allPairs. fits_credit and the two competing exits finish the contradiction. |
| SignLogCapMachine LowerMachine, SignLogCapOwnerMachine OwnerMachine and SignLogInstalledUpper/Owner UpperAt, OwnerAt and their works projections | Full order supplied or required, with actual machine readiness. Neither an old-width bound nor its converse is a field. |

**Price change = 0 µG.** No listed Lean consumer uses the rejected
implication. Keep the existing flagged event, raw overflow allowance,
repeat allowance, Rates.loss and enlarged deficit budgets. The gap is
in transferring the old-square prose to the enlarged test. In particular
do not replace the full-order premise of completed with an assertion
about the first B offers without also changing its caller. The remaining
physical input obligations are independent of this distinction.
