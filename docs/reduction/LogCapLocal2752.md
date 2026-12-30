# Universal termination of the capped signer at 2,752 bytes

## Approach and estimate

Fix S = SignerLog.sub with instruction digest eb9d8170…51ce3. Use
[LogCap.Local](../../src/SignLogCapTermination2752.lean) directly.
One entry, at most 15 attempts and a scan allowance that shrinks
with each failed payment cost at most 67,017,582,400 cycles. The
margin below 2³⁶ is 1,701,894,336. This estimate is conditional
on the segment bounds below. It is for arbitrary fixed answers,
even when every offer hits the same bucket or no top pair exists.

Reviewed f0f9f0b59f. Unlinked SignLog modules below refer to branch
bramcohen/w8-cap-active at 6ec9f6fc9e, in src/ with the 2752.lean
suffix. The scan and skip also have a landing branch
bramcohen/w8-cap-scan-land, src/SignLogCapScan2752.lean and
src/SignLogCapSkip2752.lean. Statements found in source are
distinguished from remaining proofs. The [check](scripts/LogCapLocal2752.py)
verifies budgets and counter inequalities only.

**Remaining proof obligations** are the priced HT3 return with
its actual status and packing invariant, the indexed searches at
HT2, HT1 and HT0, and the owner from ring entry through termination
or retry. The paid launch already has a proof. Two details affect
the choice of interface. A larger top price fits Local directly,
and reaching the next offer after a callback costs ordinary cycles
that have to come from somewhere in the search induction.

## Exact goal

For each h : Hash and x : Input S.sizes .sign let z be initialState S
.sign x. Write F(P,t,b,o) for FixedSegment (S.image .sign) h P t b o.
For **each** h,x choose two predicates R and P of type
ℕ → ℕ → MachineState → Prop. Write A(i,j) for j < 15 and
i + 2²¹j < 2²⁵. Write K(i,j,t) for R i j t or (¬A(i,j) and
t.pc = 0x136c). Supply all six fields.

1. F(R 0 0,z,650000,4415500000).
2. For all i,j,t, R i j t implies A(i,j).
3. For all i,j,t, P i j t implies A(i,j).
4. For all i,j,t with R i j t, F(λu. K(i+1,j,u) or P i j u,t,1,470).
5. For all i,j,t with P i j t, F(K(i+1,j+1),t,9000000,2830000000).
6. For every t with pc 0x136c, F(λ_. False,t,0,3).

A [fixed segment](../../src/VerificationFixedHash.lean) may close
instead of reaching its postcondition. Charge every executed call
at its actual block count and answer it by h at the actual query.
Repeated queries use the same answer and still incur the charge.
The two ledgers are upper bounds. No assumption of a valid key,
a complete execution, a random transcript or distinct answers enters
these quantifiers.

## Available scan, guard and exit proofs

Choose tree and mark at the top return, then R = Ready z tree h mark
and P = Pay z tree h mark from [State](../../src/SignLogCapState2752.lean).
On a miss one may choose arbitrary witnesses as the entry closes.
ScanAt has the actual i in x25, limit j in x26, j in PAID,
a length-j history, both bitmap and log facts, target, and Carry.
Pay retains the pre-scan state, history, selected place and Paying
at 0x13c0. Ready.active and Pay.active give fields 2 and 3.

* LogCap.installed in SignLogCapInstalled supplies
  Windows. [Guard](../../src/SignLogCapGuard2752.lean) proves reject
  on the whole PC fiber, giving field 6. skip_steps increments and
  checks x26. restore_steps checks the advanced index after a blocked
  pick. Both compare against the old j. The comparison is unsigned
  on bounded naturals. Equality and overshoot lead to 0x136c.
* SignLogCapScan supplies call, route and history. SignLogCapSkip
  proves ScanAt.direct and ScanAt.marked. SignLogCapVisit combines
  these in ScanAt.tail and scan with installed.back. Preparation
  and one hash followed by at most 413 ordinary cycles give one block and 425 ordinary cycles.
  Weaken to 470 ordinary cycles for field 4. The nonblocked pick stops at Pay.
* [Limit](../../src/SignLogCapLimit2752.lean) and
  [Resume](../../src/SignLogCapResume2752.lean) handle a changed j.
  AfterWrite.finish at 0x1450 needs stack base 0x18d0, i′ ≤ 2²⁵,
  memory at 0x18d0 and 0x18d8 equal to i′ and j′, plus R on
  active reentry. With i′=i+1 and j′=j+1, j′=15 stops before the
  helper. For j′<15 the low word is exact and the shift cannot wrap.
  The branch tests i′ against 2²⁵−2²¹j′. The helper and restore
  together with the preceding dispatch fit 37 ordinary cycles.
* [Back.exit](../../src/SignLogCapExit2752.lean) includes the return
  dispatch and this work at 0,54. Status 0 writes the correct failure
  record then resumes or stops. Status 4 rejects directly. To use it
  prove caller PC, stack base, original liveness and j≤i, advanced
  counters, old length and Both, Carry and SavedFor on that same
  caller state. The write fits because j < 15 < 26. In particular
  do not resume with the tree's temporary x26.

## Entry and the two prices

SignLogCapEntry.entry uses four ordinary setup instructions followed
by a segment from Signer.Entry.treeState z to PackedTopBack z tree mark
and then top_exit costing at most one block and 55530 ordinary cycles. The latter handles zero
status by the two-instruction rejection branch, and nonzero status
by selected, including the first limit installation.

| Source for the tree segment | Blocks | Ordinary | Full entry ordinary |
|---|---:|---:|---:|
| SignLogCapEntry.entry premise | 609051 | 4288985052 | 4289040586 |
| SignLogIndexedPrice.paths_of_price premise | 609051 | 4408522852 | 4408578386 |
| Walk estimate below | 499864 | 4197830338 | 4197885872 |

**MISSING** a priced packed return. A PC-only postcondition in
paths_of_price suffices for its use on a successful abstract pair.
It gives neither the result classification on a miss nor PackedChoice
on every hit. For the larger price repeat the four-step prefix and
bind top_exit directly. Weaken 609052,4408578386 to field 1. This
leaves 6,921,614 ordinary cycles. Neither SignLogCapAssembly.Assembly
nor local_of_rows accepts the larger price as written.

One construction follows docs/reduction/SignLogHT3WalkReturn2752.md
on the same branch. Keep the HT3 launch and walk cuts identical.
For the launch take the prefix ending at first seek of the loaded
leaf execution, restricting to the signer windows. Charge 380724
blocks and 90000000 ordinary. If using a later launch cut, split
the actual trace there and remove the already executed part from
the walk. Count paired capacities C=59570, D=C/2, squared capacities
Q=119499898, R=Q/2. The two scans spend at most 2C blocks. For
each earlier-entry or partner comparison use the respective walk
charges 24Q and 14R. Charge at most 1500 per insertion, draw, use
or frame in the account 3C+3D+824. Include the interrupted descent
and the final return. These bounds give the third row. To formalize,
induct on the remaining visits and slot capacities with the saved
parent and cursor invariant, retaining an actual Steps/hash path
and additive ledgers at each return. Merely knowing the length of
a stopped trace would not bound multiplication costs.

On status zero use SignLogCapTopBack.top_zero and the vacuous pack
field. On success retain Accepted, Readable, Workspace, CallerFrame
and the exact pair from the two-pass simulation. Apply top_accept.
Transport the untouched pads from that same path. In
SignLogIndexedBootReturned, packed_of_top_back uses the equality
of chosenPair to the abstract pair, root success and BootSpan.
Top.root_small then gives both quotient inequalities. Fix the
existential tree and mark to that returned state and its mark
before weakening. The scalar price alone cannot choose them.

## Paid launch and a handoff that keeps the decode

SignLogIndexedLaunch.Pay.launch proves the launch premise of
SignLogCapCountedAssembly.CountedPaths. LaunchHT2 and Enter .ht2
unfold to the same facts. ScanAt.launch uses at most 5833 steps
and 6058 ordinary cycles, well inside 3075642. It uses
SignLogIndexedDecode.ScanAt.attached at the actual Paying state.
This yields a **310-step, 424-cycle** decode, and ht3_run gives
the walk. ScanAt.initial_request and ht2_counts_word give the
request and Tables at the same endpoint.

The requests have n = 2²⁵−(i+1) and b = 26−(j+1). The latter
is intentional. [Pending.paid](../../src/SignPathReturn.lean)
asserts PAID+b=26. Active implies b>0 even on payment fifteen,
so Pending.index supplies the advanced index unconditionally here.
The executable guard uses PAID, never this auxiliary b.

**Two ways to use the handoff**.

* If the owner proof needs just AtRing and Tables, the existing
  counted_rows in SignLogCapCountRows consumes the launch,
  CountedSupply for each layer and this owner proof. AfterBuilder
  is sufficient for CountedSupply by SignLogOfferReveal.counted_report.
* For SignLogRingCompared.paid_inputs_guard keep the **actual**
  Paying and decode. AtRing existentially stores a decoded state,
  with no Steps witness from the paid state. Even
  [Stores.Decoded](../../src/SignHistoryAttached.lean) specifies
  coordinates and profile without specifying all the digest digits.
  The guard comparison uses digit 46. Do not infer this fact by
  choosing a fresh decode unrelated to Ring.fields.

For the second route open Pay once. Fix fs, old, p, t and digest
a = h(index z h i). Replay the proof of ScanAt.launch keeping the
witness d from attached and its run. For each layer l take the
intermediate predicate on u to be exactly

    Request extra old d p n b l u ∧ Tables u.

Use Ring extra old d p n b u ∧ Tables u for the last intermediate
predicate. All five original witnesses remain in scope. Obtain the
Report, Preserved, final Tables and fixed segment from CountedSupply
applied to this precise request. Bind the segment, substitute the
reported endpoint, and apply counted_exit. Its success branch
carries Following for **this d** and the table by handoff_tables.
Its other branch gives K(i+1,j+1) by lower_back and Back.exit.
Unfold Following on each of the three layers. HT2 gives the HT1
request, HT1 the HT0 request and HT0 the ring. Thus the intermediate
predicates are available as the three existential witnesses of
SignLogCapRows.Rows **inside** the proof for this Pay. There is
no need to recover a dropped witness from AtRing. At the ring use
the selection to get pick, the original decode run, legacy_initial,
the high input frame and the identity of extra with retryExtra in
paid_inputs_guard. Prove the needed normalized high frame separately.

## Three lower searches

Here is the outstanding CountedSupply construction. Charge the four
launch steps and the exact builder blocks, subtracting 130 per block
from the builder's inclusive cycles as in [Builder](../../src/SignLogCapBuilder2752.lean).
The search budget is separate. A report costs row ordinary minus
3082492 before its outgoing transfer. The latter costs 6850, 7388
or 6705 on the corresponding success, and at most 54 on failure.

| Layer | Builder blocks | Builder cycles | Search blocks | Search ordinary |
|---|---:|---:|---:|---:|
| HT2 | 570411 | 124854769 | 1530327 | 664545366 |
| HT1 | 917683 | 211107625 | 1293081 | 600436712 |
| HT0 | 570411 | 124854726 | 1296448 | 618190368 |

**MISSING** a continuation from each actual builder output to its
first report with these bounds. SignLogOfferStart.Seek asks for an
invariant initialized at every LogHeap.First with 2C blocks and
W = 11(P−c²) + 5120c + 764C ordinary, including 40 + setupCost
for port setup and descent. Here C is total nonroot capacity,
P sums squared sibling capacities once per pair, c is one root
child capacity. SignLogOfferLoop.Search must reach Stop preserving
Transfer and pad, then reestablish the invariant for every Again
at the remaining budgets. The callback itself is external to Search.

Use the [indexed representation](Uniform2754WorkerThreeLogTermination2752.md)
at each suspension. Keep stack path, frozen sibling prefixes, link
slots, root cursor, remaining offers, veto, saved caller and live
leaf data. At setup clear the heads before reading them. Prove
that the allocated slots and 512-byte head ranges stay disjoint.
Induct by descent depth during a request and remaining list suffix
during a scan. Insertion reserves a new slot before testing, including
an unsuccessful final attempt. Count each deeper partner pair once
and each earlier comparison in a child once, costing at most 4 and
7 ordinary cycles respectively. Charge the two indexed sides up to
256 ten-cycle tests per attempt. On group overflow or an empty
child, prove the actual miss branch. Zero partner links end that
sweep. A yielded partner stores the address of its next link slot.
On resumption start from that slot with the opposite list frozen.
A fresh request must either consume capacity or unwind to a miss.
Prove the installed linear spans within 764 per allocated slot,
including setup, frame initialization, early returns, production and
the final unfinished descent. The hash debit is at most two per slot.
Retain the selected child pointers for Stop.path and preserve stack,
link, full control count, table and pad on every search transfer.

### Charging a resumed root match

There is a potential accounting gap in applying Seek literally.
[The instruction account](Uniform2754WorkerThreeLogCap2752.md)
assigns up to 56 ordinary cycles **per offer** to seek through
orientation. Search has no 56M term. Its callback begins at Stop.
A proof using that debit cannot also spend the whole 206M on the
callback. This observation does not disprove the stronger Seek.

One sufficient repair is a variant of the loop returning the same
CountedSupply. Keep W for the non-offer work and allow up to 56
additional ordinary cycles on a search span ending at an offer.
Debit these only for an actual offer. The plain miss exit is covered
by the linear allowance and the short callback. Keep the combined
reserve 206m + 65536(14−f) for m offers left and pad f < 14.

1. For a continuing undrawn result use 39 ordinary from priced_enter,
   at most 73 for the body and at most 25 for the returning path.
   [UpperOffer.resume](../../src/SignUpperOffer.lean) gives Steps
   with cost exactly its length 24 or 25. Transfer the same steps
   to the capped suffix using the windows of SignLogOfferContinue.resume_run,
   retaining Steps alongside Quiet. Match the endpoint by deterministic
   execution. Then 56+39+73+25 = 193 ≤ 206. The coarse return_cost
   bound 61 alone does not justify this split.
2. A continuing drawn refusal has f′=f+1<14. Even the loose bound
   56+39+12179+61 fits 206+65536. Every continuation has m′=m−1.
   The old credit cannot be restored by a subsequent search span.
3. A terminal arm has at least one unused draw allowance, even at
   f=13. Spend it once on the last span and callback, drawn or not.
   An immediate miss uses no hash and at most five instructions.
   The refusal limit and acceptance both have no successor.

This induction needs only FixedSegment and the report for termination.
For simultaneous stopped traces also increase the separate instruction
allowance by 56 per callback and recheck it. If comparison against
every abstract Again successor is too strong, induct on the actual
callback successor produced by the local steps, preserving all
directory and path fields explicitly. Prove the updated search and
report together for the request at hand. The transfer and pad
conditions must still hold at each actual cut.

## Owner at 0x69cc

SignLogRingSearch.physical_search already takes the Ring witness
to SearchStart, uniformly over heights 4,5,6, at 807293 blocks and
45051910 ordinary. It uses the height, stack and installed parameters.
This step alone needs no normalized decoder comparison. The stronger
handoff above permits using that comparison when proving the search
and selected-record invariants.

**MISSING** the continuation through all menu calls and search,
with typed exits and retry frames. Use SignLogOwnerRow.owner_row
as an accounting identity. Menu invocations occur inside the walk.
Accumulate them on the same trace. Avoid assuming a contiguous menu
prefix followed by a search with no menu calls. Also reserve hit
work before weakening the final exit to four million cycles.

* Retain the cleared flags and record layout at SearchStart. Preserve
  the needed input bands, PAID, index, saved failure fields, count
  table, history and Carry through initialization. If a projected
  SearchStart forgets any of these, compose inside the proof of
  physical_search before discarding its frame. Check each disjoint
  write interval, including the directory clears.
* At a tip cache miss run the six chains and final hash, write
  the result and set the flag. At a hit read the saved result and
  preserve the cache relation. Either route must debit the actual
  steps. The child construction on bramcohen/w8-child-insert,
  src/SignLogCapMenuComplete2752.lean, gives a stopped prefix and
  cache update. Split its charge into the menu price and the
  earlier-entry tests. Recover charged Steps and hash segments,
  since an instruction count alone gives neither ledger. Each
  allocated tip incurs at most 49 blocks and 2630 ordinary for
  the menu, with at most max(16·616,32·274,64·211)=13504 tips.
* Use the same finite slot induction with c=12250, C≤63620,
  P−c²≤23224848 and M=1150000. Preserve selected sibling links
  and menu records, not only the counter. Debit all callbacks,
  including veto and refusal. Use the owner control address
  0x100000. Prove the owner-specific cost of reaching the offer
  and the nondraw callback jointly within 206 by counting the
  seek, setup, judge and return windows as in
  [the cycle account](Uniform2754WorkerThreeLogCap2752.md).
  Do not apply a lower-tree theorem with control 0xb2000.
  Fourteen possible draws cost an additional 14·65536 ordinary
  out of the four million reserve.
* For status 1 produce OwnerCodec.Returned, the depth equation
  k+height=36 and Opening.Ready from the retained route, tip
  records and callback result. SignLogOwnerTerminal.selected_terminal
  gives the closing segment at 0,84945 using log_layout, tail_code
  and reject. No acceptance hypothesis on the emitted bytes enters
  this termination proof. On status 0 or 4 use Back.exit with
  caller PC 0x7190, 0x7248 or 0x7300 for heights 4,5,6.
  Reconstruct its fields from the ring request and the preserved
  frames as in lower_back. The two endpoint charges are alternatives.
  After the draws and the larger endpoint, 2997551 ordinary cycles
  remain for common control within the reserve.

The owner bounds add to 2746229 blocks and 688266438 ordinary.
The first three rows with their handoffs and the owner give
8924590 blocks and 2773897842 ordinary. Apply Rows.paid to obtain
field 5. All numbers include the unsuccessful case, with the
unreached suffix charged at its upper bound.

## Assembly and proof cost

Package fields 2–6 in Loop and pair it with field 1 under the two
predicate witnesses. With the smaller top price and the original
owner interface this is SignLogCapAssembly.Assembly.local_run
applied to installed. For the relaxed entry or strengthened handoffs,
use the Local constructor directly. Local.run and Local.terminates
then give the universal signing case. No rare-event exception is
available.

Build Certificate S 502029 by its eight fields as in
docs/reduction/LogCapAlignment2752.md on branch
bramcohen/w12-cap-alignment. Use sub_admission, direct completeness
at the common lost event, compressionBudgets_iff with the transported
key moment and signMoment_le_direct followed by AverageSign.direct,
the first three projections of Verifier.LayerBudget.limits_proved,
the separate security proof for S, and LogCap.termination. Its
key argument is the second projection of Keygen.total_and_terminates
at transported KeygenTie.keyEvidence. Its verifier argument is
the last projection of limits_proved. This avoids the static
register and fuel interface of MachineEvidence.sign_path.

For elaboration split the larger entry, the fixed-witness row,
and the direct assembly into separate small proofs. Keep the
installed code opaque behind CodeAt and the existing path lemmas.
Use one induction per repeated instruction interval, then compose
opaque bounds. Prove the three numerical specializations by reduction
on the layer only. No enumeration of hashes, inputs, records or
machine states is needed. This plan has no measured Lean build yet.
