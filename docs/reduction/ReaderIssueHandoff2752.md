# R3 Lean handoff for the capped signer

Inventory at main 3304de9868068526272eddc925081706f95d4706.
Names below omit the src/ prefix and .lean extension. Proposed file
names are new. The proof order follows
[ReaderIssuePaused §5](ReaderIssuePaused2752.md) with the installed
sites of [ReaderIssueTransitions](ReaderIssueTransitions2752.md).

**Assign the new one-demand induction to a strong-model worker.**
Give that worker the cache invariant and the inductive machine
interface before splitting the six row instances. The ordinary
pending-list algebra, the Boolean recursion and much of the
physical root setup already exist. The missing theorem combines
them with a height-indexed supply proof for suspended descendants.
A second substantial induction is needed to relate the mutable
owner cache to the nondraw reference on all live slots.

## Baseline and dependency boundary

The target is SignLogCode2752 at traversal snapshot 2a90ec48e,
instruction digest eb9d8170…51ce3. The pinned main still has the
955d7e95 image in SignLogImage2752. Keep pure lemmas independent
of the image. For machine lemmas take an image with local CodeAt
premises, or work on the integrated capped-image stack. Reuse old
Steps only over fetch-equal windows. The six changed scan and
append sites, Full jumps and status-four behavior must be checked
against the installed words. HT3 and its recovery are outside R3.

Here is the suggested file split. Entries in the middle column
list main sources. The traversal branch is listed separately below.

| new module | existing sources on main | missing result |
|---|---|---|
| ReaderIssueSplit2752 | Uniform2752MaskRows, Uniform2752MaskOwnerWitness, SignLogRowDraw2752, SignLogOrders2752, SignDirectList2752 | concrete block embedding, packed root list and answer equation |
| ReaderIssueStrips2752 | Alias29PortDisc, Alias29PortShape, Uniform2752JoinReuse, Uniform2752JoinCursor, Uniform2752JoinPartner, Uniform2752JoinState | ordered index-to-value correspondence and old-width room |
| ReaderIssueIndexed2752 | SignLogCapFreshDraw2752, SignLogCapFreshDescend2752 | indexed root cursor represents exactly the pending partners, insertion is Fresh |
| ReaderIssueMenu2752 | SignMenuMiss2752, SignMenuRun2752, SignMenuCachedRoot, SignMenuReturnedLinks | live cache agrees with the fixed reference at every occupied key |
| ReaderIssueDemand2752 | Uniform2752JoinState, SignLogUntilPrefix2752, SignLogCapFreshDraw2752 | one output with recursive frame restoration |
| ReaderIssueLower2752 and ReaderIssueOwner2752 | SignUpperOfferCall, SignOwnerOfferCall, SignUpperOfferHash, SignOwnerOfferHash, SignHT0Callback, SignLogRefusal2752 | instantiate entry, tip, join and callback transitions on the target |
| ReaderIssueReturn2752 | SignDirectList2752, Alias29Refusal, Uniform2752DrawJudge, SignLogRowLimits2752 | false loss on the reference list forces first return one |
| ReaderIssueFacts2752 | Uniform2752MaskFirstFacts, Uniform2752ReaderLog, Uniform2752ReaderLogAssembly | upper and owner issue projections on concrete rows |

These are source-level findings. The existence of a file or theorem
does not imply that it has been built against the integrated image.

## 1. Split, short, embedding and loss

Take the R2 package as an input parameter before instantiating it.
For each fixed row input it must give a nondraw reference generator,
a short predicate with the MaskFirstFacts loss bound, and, under
nonshort, the node-wise old lengths, ordered tips and joins, Nodup,
bucket counts ≤256 on both root children and enough root matches.
Keep witnesses for every child. Root.Good alone has only the two
root-list Nodup fields and a length bound.

Main has TreeModel and RootModel in SignLogCapNondraw2752, singleTip,
doubleTip, unaryStep, joinNode, good_no_twins and
rootOf_order_eq_stopped. They concern specified builders and their
stopped lists. For example good_no_twins projects the two evaluated
lists with lengths and Nodup. To recurse at a child retain the
builder derivation at that child. The sim argument of
capLocal_of_rootModel remains a premise. SignLogCapSlotCouple2752
provides coupleEquiv_fresh, pr_coupled_le, slot_repeatsCap and
slot_bucket_le. Check the width before applying the latter. Its
domain uses rowChildCap and its conclusion uses deltaCap.
CapRowBounds2752 supplies bucket_overflow_iid_le and
row_bucket_overflow_le. Uniform2752JoinTails supplies any_short_le.
Those bounds do not themselves construct the old-width R2 package
or the installed simulation. Charge overflow once in R2.

For the split use LogRows.drawSplit and draw_read. Make f an
embedding into the actual J of layoutDeep D. Header.draw lands
in LogRows.R D i.val p, whose membership also includes the layer
bound and exclusion of KeyWord. Project to J by retaining the
same element of D and its row equation from Header.member.
Injectivity follows by Subtype.ext then h.draw.injective for the Header witness h.
For leaf, layoutWith adds deepAt to F only. Its J still consists
precisely of cells with the specified leaf row. Use the fixed
address digits, LogRows.header and inclusion of the whole packet
family in D. For upper addresses choose a representative place
by filling irrelevant lower digits with zero and prove the
digit and upperDigits equations for that address.

**Index convention.** Use Orders.pack, pack_injective and
payload_pack. The four actual limbs equal Orders.wire (left,right).
LogRows.payload is an arbitrary equivalence from Fintype.equivOfCardEq.
The arithmetic integer left + 2^128·right in the paper specifies the
limbs, but it is unsafe to use this integer as the index of Header.draw
without changing that embedding. With the inherited embedding set

    L = ((disc agree X Y (2*m)).map Orders.pack).take U
    pairs = DirectRows.listSeries L len unique
    sp = LogRows.drawSplit f
    answer j = BitVec.ofFin ((sp.equiv v).2 j).

Here m is oldWidth and U is (data ℓ).offers. Use disc_nodup,
List.Nodup.map, take and the root length bound. If starting from
Root.order instead, Root.priced, Root.size and Root.unique give
the same list under Good. Rewrite answer (Orders.pack pair) by
draw_read, then expand f, Header.draw and payload_pack. This is
the cell at the actual packet. SignLogRowExecution2752.Header.answer
is the related refresh-table statement, with a different block type.

## 2. The cursor already proved, and the one still needed

On main JoinReuse.step test m m s lists ordered index pairs. Define
value(i,j)=(X[i]!,Y[j]!) with a default supplied by the label type,
and test as the reference match on those two values. Prove

    (JoinReuse.step test m m s).map value = Match.newp agree X Y s
    (JoinCursor.stream test m m s).map value = Match.disc agree X Y s.

In the first lemma split parity and s/2<m. In bounds identify each
take with the corresponding map over range via getElem equality.
Filter and map preserve order, which a membership equivalence alone
would lose. Out of bounds both strips are empty. For the second
induct on s with JoinCursor.next and List.map_append. This is the
only bridge needed between these two pure enumerations.

Use JoinCursor.Inv test m m u s out q, which records
out ++ q = stream test m m s. In Idle use s and q=[]. In Scanning
use **s+1** and q=JoinPartner.pending test s c (J−c), even though
physical STEP remains s. Reuse JoinCursor.step_eq, lazy_draw,
emit, resume and finish. JoinPartner.initial, begin_row, empty,
advance, next_hit and save handle the physical skips. Below root
JoinState.Frame is already the paused frame, including a nonzero
one-past cursor. Use Frame.fresh, Frame.live, Frame.delivered,
advanced, saved and Frame.prefix. At Idle with s=2m the seen
equation contradicts out.length<u by the mapped length bound.
This supplies j<m before descending.

At root retain Inv but replace the pointer part of Frame. On
the traversal branch SignLogHeapRootDet2752 already has
tagged_nodup, link_inj, linkAfter_split, rootRest_row and
rootRest_zero. Supply the split by mapping the filtered partner
indices to installed addresses, cutting at the just-consumed
partner. Map the resulting head back to the oriented occurrence
via STEP parity. A null cell at the end still has a nonzero
address. For insertion combine the old-prefix length in each tag
with the new member's occurrence and Nodup to prove Fresh. Keep
the tag and both payload limbs separate from mutable +28 links.

## 3. The two substantial inductions

### Cache, new

SignMenuMiss2752 gives quarterCall, halfCall, fill and piece.
SignMenuRun2752 has call_walk, call, Table.keep and Returned.keeps.
SignMenuCachedRoot has through_cached. Use SignMenuReturnedLinks
for Returned.half_child and Returned.half_inMenu. These are local
run, frame and link results. Supply fetch transport on the unchanged
menu window. Retain the concrete packet and answer at each chain
step before projecting to the weaker Returned. In particular the
rootRequest argument to call refers to an intermediate machine
state. Its equality to the reference request must be proved.

Define ValidCache relative to the fixed nondraw assignment, position,
width, normalized row-two values and capture degrees. Include all
live endpoints, marks and links of ReaderIssuePaused §3. Generalize
over the owner and the other slots. First prove the downward degree
induction once on a chain and its captured value. Derive the
hit-or-fill postcondition for a quarter, then for a half using two
quarters, then for the tip using two halves. Each operation returns
ValidCache together with its pointwise result and the frame on the
waiting tree. This formulation composes on the dynamically requested
order. It does not precompute the cache in the order of the
probability proof.

### One demand, new

On main SignLogCapFreshDraw2752 has CapSeekWindow for words 0,
6–32 and 51–54, root_fresh_descend, child_return_fresh_scan,
reload_resumed_with_step and advance_half_step. Both paths into
the scan reach word 38. fresh_draw_cycle takes childSubtree as an
argument. That argument is a principal missing theorem.
SignLogCapFreshDescend2752.root_fresh_descend_prefix already gives
the stopped path for entry under its window and stop-exclusion
premises. SignLogUntilPrefix2752 supplies Prefix.ordinary, hash,
trans and finish. Use the actual caller cut on each row. Avoid a
blanket lift of arbitrary Steps without control-flow exclusions.

Use an inductive relation over a finite reference tree carrying
all node lengths, ordered records, child addresses, pending-list
evidence, flags and disjointness. For a nonroot frame at seek
with r<u, prove existence of a finite prefix to word 18, x4 still
the supplied frame, record r committed, count r+1, same ancestor
and sibling projections, updated recursive relation and ValidCache.
Return the slot and the equality with reference entry r. A root
variant ends at the next offer with oriented pair pointers and
the saved cursor. Keep its postcondition independent of the
subsequent decision.

Induct on subtree height, generalizing over all machine states,
output counts and suspended ancestors. Inside a join induct on
2m−STEP. First build the row lemma using the smaller inner
hypothesis only for exhaustion. Then handle fresh descent via the
smaller height hypothesis followed by that row lemma. On suspension
invoke the row lemma immediately. A matched row returns directly.
Use the caller's preserved frame to reconstitute its invariant
after a child commit. A prefix theorem for a suspended frame
cannot by itself establish that any further output occurs.

On the traversal branch reuse SignLogHeadInstall2752.install,
SignLogHeadScan2752.prepare, SignLogHeadFollow2752.follow and
SignLogHeadAppendExact2752.indexed_exact at the helper sites.
For HT inspect SignLogHeapRuleResume2752.resume_step,
SignLogHeapRuleChildRun2752.MatchAt.run_root and
SignLogHeapRuleMatchRun2752.MatchAt.run. Check their phase
preconditions before projecting. SignLogHeapSearchDet2752.search_pair
compares realizations and permits a miss. Supply from the reference
and exclusion of a premature miss are additional R3 conclusions.
The owner's cache and private tip loop require their own
instantiation. SignOwnerRootRows and SignOwnerSeekRow on main
give useful ordinary-row equations, but the indexed root has
different cursor semantics.

## 4. Callback and first return

Use the same L and answer as in §1. The main theorem
DirectRows.refusal in SignDirectList2752, applied to carry, answer,
L, len, unique and 14, rewrites the exact exhausted hypothesis
to the following simpler premise.

    lost (strictHit carry) (matchOffer carry) answer L 14 = false

This avoids all Fin tail casts in the machine induction.
Alias29Refusal defines lost. Induct over the remaining list,
generalizing k, machine state and consumed prefix. Maintain
L = consumed ++ remaining, PAD+k=14 and physical credit ≥
remaining.length. SignLogRowLimits2752.priced_le supplies the
initial inequality. Empty and zero cases contradict false. In
the cons case use one root demand and the answer equation.

* strictHit true means acceptance by Uniform2752DrawJudge's
  accept_strict_eq_ok, even when the list tail is empty.
* With strictHit false, matchOffer true means refusal by
  bad_iff_offered_sdiff_selected and the two filter definitions.
  Recurse with one less refusal credit. The false suffix excludes
  both zero new credit and an empty tail.
* Otherwise skip and recurse with unchanged refusal credit.
  Again the false suffix excludes an empty tail.

This is a short structural induction once the machine postconditions
are available. Uniform2752CarryPath.Policy.step_accept and
HonestRetryTape.exhausted give the direct formulation as well.
Prefer the list formulation if using DirectRows.listSeries.

For machine transport reuse submit and through_hash in the two
SignUpperOfferCall/Hash and SignOwnerOfferCall/Hash families.
SignUpperOfferResult.resolve and SignHT0Return.resolve supply
the original return cases. SignHT0Callback.after_hash handles the
owner decision. In the capped tree, use the changed status-four
exit in SignLogRefusal2752.Row.returns, or exclude four by the
suffix premise and transport the untaken branch explicitly.
The upper traversal branch also has SignLogOfferDecision2752
decision_return and SignLogOfferContinue2752.resume_run and
select_run. Retain the saved cursor, count, link, ports and
ValidCache at continuation. Resolve the stop convention separately
if a supplied prefix stops after the caller instead of at it.
ReaderIssueTransitions §4 gives the physical postconditions.

## 5. Rows, completed witnesses and final constructors

Main has UpperRow and OwnerRow in Uniform2752MaskUpperWitness
and Uniform2752MaskOwnerWitness. Uniform2752MaskFirstFacts defines
UpperFacts and OwnerFacts and consumes them in firstPasses_of_facts.
LogReader in Uniform2752ReaderLog takes ft, fs, fb, fo as fields.
Uniform2752ReaderLogAssembly takes them as arguments. These
consumers do not construct the concrete issue fields.

Request from R1 the upper tag and zero-witness elimination rule
giving the actual search start, fixed input, block restriction
and completed zero at the caller. Main has
Uniform2752.Asked.eval_on_calls in Uniform2752AskedReads and
Uniform2752.Asked.calls_on_calls in Uniform2752IssuedFrame for
replay as in LowerSetup §3.1. Apply §4 on that invocation
and compare the two Prefix.finish results at the larger length.
The disabled tag has no witness. For owner, instantiate the
isolated start, use placement fresh to rewrite the installed
block restriction and apply §4 positively. Preserve the default
carry case. No successful sign witness is required for owner.

Complete the four records in order HT2, HT1, HT0, owner with
judge indices 3,2,1,0. Instantiate split, short, pairs, carry and
loss from the same package used by issue. The downstream
UpperFacts.firstPass and OwnerFacts.firstPass are already on main.
The concrete ReaderRowsLog selectors, R2 realizations and R1
machine identifications are external inputs to this division
of labor, not consequences of the issue projection.
