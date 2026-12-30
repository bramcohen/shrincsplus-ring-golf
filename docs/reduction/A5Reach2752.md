# What the capped signer needs at a paid visit

At w2-a5-integrate 8a234639ff and its ancestor astra-w19-a5-permit cc62822f8b the A5 cover already has a Lean proof in SignLogA5Actual2752. This is a source audit. Compilation is a separate check. Fix sk, m and h throughout. Write z for initialState SignerLog.sub .sign (sk,m), F for 2^25, D for 2^21, K for 15, and P for evalWithAnswerFn h (Top.root Top.scanFull sk).

## Return and selection

If P = some p then there is a tree with LogCap.BootProof.Returned sk m h p tree (SignLogIndexedBootProof2752). Its PC is 0x1010, x10 is nonzero, Chosen holds for z and mark p, chosenPair is p, LOG is zero, words 16 and 24 agree with z and BootSpan holds. For some n ≤ 4416094483 and query list qs, Prefix and TracePrefix from Entry.treeState z to that same tree hold for n with stop either, the latter with qs, and every q in qs is common. An arbitrary later occurrence of this PC would be insufficient.

Indeed beforeTip gives the live call, leaf builder and initial seek on the installed image. sign_full simulates both passes. commonSim transports the ordered calls of the restricted simulation using scan_queries, and the return postcondition and root_narrow identify the pair. Composing these stopped prefixes gives topAgreement, whose returned theorem identifies the first return with both the priced run and the traced one. This argument already appears on both branches.

Take v = evalWithAnswerFn h (startup sk m). It is CapIssue.atScan z h by evaluation of bind and pure. For the same tree we obtain Started sk m h v, ScanB z tree h (mark p) [] 0 0 v, SelectedB z tree v h (mark p), and PaidProgressB z tree h (mark p) (visit sk m). To retain the exact state, use Returned.boot and boot_before_scan to move BootFrame to bootRun. The two root bounds give both quotient bounds. Together with the frame and BootSpan pads they give Carry. boot_front gives the scan, with empty history by length, and identifies its calls with those already proved common. The bank survives by first_mem. Apply selected with owner_startup and Started, then paidOfSelectedB.

In particular for each ScanB at fs,i,j,s and place q selected by selectPhys (mark p) fs a with Paying s u i a q, set a = answer z h i and T = (program v).S (saltAt z h i) a. Reached h T q (SignLogTargetMatch2752) asserts Clean on s3 at top q.2.2.2, s2 at suffix q.2.2 after r3 succeeds, s1 at branch q.2 after r3,r2 succeed and s0 at leaf q after all three succeed. Each later input is the preceding result's payload. Clean means every call is permitted at that address. This follows by projecting selected, which uses physicalLaunchGoal and launchVisit. Started.result transfers the outcome. Blanket startup memory equality would fail even at j=1 since ScanAt.paid reads 1 at 0x18d8 while startup reads 0. This conditional observation makes no existence claim for a retry on any particular h.

For P = none retain the flag in sign_terminal. Use liveCall.finish on its terminal and saved witnesses. The resulting PC is the return PC and the flag for none is zero. Compose commonSim with beforeTip as above and use CapIssue.top_miss on the prefix. sign_full alone drops this negative flag.

## Two continuations

ScanAt.live says j < K and i + D*j < F, hence i < F − D*j, and ScanAt.bound stores this latter limit in x26. A failure continues in ProgressB only under Active (i+1) (j+1). It prepends the actual failure and preserves ScanB. On success the conclusion is Succeeds within 2839000000. This is enough for installedActualCover. It gives no bytes on success and asks nothing of an inactive failure.

VisitsCap in SignLogCapIssuance2752.md is spelled CapIssue.Paid in SignLogCapIssueLoop2752. For n < F, k < K, i = F−(n+1), j = K−(k+1), take top tree tag, Arrived z h s, ScanAt z tree h tag fs i j s, selection of q with a = h (SaltWire.index z h i), Paying s u i a q, and Steps im (reply s a) r c u with c ≤ 413. The conclusion is

    Issued.Path h im True (fun w => ready z h top n k w ∨
      Issued.Issue sub wire (accepts h m pk) (salt z h n) a w) u.

Here ready requires Arrived and a top-related Ready at F−n,K−k. This S11 statement requires actual paths including closed failures and a verifier suffix. An exit equality cannot supply it. In particular on an inactive failure the A5 implication has false antecedent even for i=14,j=14. The successor would have 15 payments. This refutes using the A5 implication alone as the path witness.

For the exact tree above specialize top to equality with tree and mark p and pk to packetKey h p. A sufficient remaining interface consists of RowSupply and PaidHalt for that top. The former gives Rows to Cut for each Pay. The latter supplies the packed salt and successful verification only at an arrived HALT with no earlier cut. Apply PaidHalt.finalOutput with tailLoaded. In paid_rows the successor indices simplify to F−n and K−k. Take the first cut, append the prefix to the past in the live case, use rejectPath in the closed case and use FinalOutput at a successful halt without a cut. This gives Paid. The initial ScanB projects to Ready at atScan, and pair_key identifies the generated key, so issue_key_rows applies with the miss proof above. The physical row and successful output producers remain separate S11 obligations. Neither is an assumption of installedActualCover.

## One search hypothesis for both paths

Fix the returned tree and mark. Assume AfterBuilder z tree h mark i j l at all indices and layers and OwnerWithDecode z tree h mark i j at all indices. Then RowSupply for the singleton top follows by Pay.rows_with_decode using AfterBuilder.supply. This uses the decoder and HT3 cost only once.

For PaidHalt we can reuse exactly that AfterBuilder. The unrestricted search premise of to_ring would also demand runs starting from requests without count tables. Instead keep the actual launch_arrive witnesses d and w. At HT2 the launch provides Tables w. Apply AfterBuilder with the original ScanAt and selection and this table, then layer_ok on the actual trace. A zero reaches a cut and a four rejects, so the report hands off. Carry its count table by handoff_counts to HT1. Repeat at HT1 and HT0. At the resulting owner R we have Ring, Tables, SameSalt d R by transitivity and both Arrived u h R and Arrived R h T. This argument needs only the installed windows.

Here is a sufficient local owner premise for the remaining successful case. Use the original scan and selection, Paying and attached entry d, and the owner facts above. For an actual halt T without a cut assume three predicates J,O,S with J R. On states with arrival to T, each J takes a positive path to CallerExit or O, each O arrives at CallerExit, S or J, and each S at y has SameSalt R y, zero padding at 0x70010 and a TypedSig accepted by images2752 for the given m,pk. These obligations concern the owner code alone. Apply owner_search. CallerExit is impossible on this path and every loop traverses a positive seek. At selection compose the two SameSalt facts and use SameSalt.read with the attached entry. Its nonce parameter is F−(i+1) = n since i = F−(n+1) and n < F. Thus selected_result gives the HaltResult path. By Arrived.halt_post its result holds at T itself. Reindex the no-cut hypothesis by F−n = i+1 and K−k = j+1. This proves PaidHalt from the local owner premise and AfterBuilder. We still require the physical transitions, typed acceptance, search and owner budgets.

## Eliminating the lower search input on the installed image

The old AfterBuilder asks for an invariant at every state satisfying LogHeap.First after a descent to the first tip. The available physical invariant in LogHeap.Logical.Traverse.Ready is at the preceding root seek and requires active = 1. The installed run has this earlier cut. One can prove the needed stronger report directly from Request and Tables, with neither an abstract Seek premise nor a need to reconstruct the root from arbitrary tip states. This proves the consequence needed for Paid and makes no assertion about the old tip predicate in isolation.

Apply builder_span and after_builder. At the actual resume PC the environment holds, the pad is zero and the safe frame is preserved. Use root_start. At the resulting state the heap is empty, its shape and links hold, and the tree word at 0xb2008 is preserved. Credit is positive, free_total supplies twice the record budget, and fits_all pays the initial potential, 62 times (credit+1), and 12 times 320 plus 2627 from work minus 40 plus the root setup cost in parentheses, i.e. work − (40 + rootSetup). These facts give Ready. Now offerSearch on framed_runs and loop_steps produce both the terminal End and a stopped trace. Precompose End with both preserved frames. The count tables and both salt words survive. Add root_start to the span. Its block count is at most twice totalRecords plus credit. Its ordinary cost is at most work + 198 credit + 14 times 65536, and its length is at most the sum of those two bounds by the zero pad. These are precisely the layer ceilings. Prepend the builder with accounting.

The same endpoint now has a Report, Preserved, Tables, a FixedSegment to that state and Arrived from the original request. Reverse the equality postcondition with a zero-cost next step when needed. This is CountedSupply on every layer. On the actual cut-free successful path use its Arrived component to peel to that report, exclude tags zero and four as above, and append the installed handoff on tag one. Thus both countedRows and countedHalt can drop the lower search assumption altogether.

## One physical installation for both owner obligations

For any `Ring extra old d p n k R`, irrespective of how the salt was
written, there exists a first seek A with all of

* `Charge h R A 807293 32881286` (allow weakening the block component),
* `SearchStart (height p) R A`, `ExtraKeep R A`, fresh counters and
  installed join headers at A,
* `SameSalt R A` and equality at 0x70010.

Here and below Charge with weakened blocks means its segment and
prefix projections with their inequalities weakened separately.
Use the single-sided `metadata_run`, `LogCharge.descend` from
`initial` for 44 rows, `blocks_price`, and `after_rows`. Retain
the copy output as well as the clear state. The proof of
`Twin.rows_extra` takes just this one side's metadata, frame and copy
output. It therefore also works without a normalized partner. Apply
`seekHeaders` from that clear state. Its ExtraFrame covers both words
16 and 24 and the log through 0x582d0 by ExtraWord.bounds. Compose
the two extra frames. Both salt words and the pad are in InputStorage
by the half-open interval [0x70000,0x70018). The charge is the sum of
price(height,44) and zero blocks, ordinary 32853187 + 28099.
Heights 4 through 6 give the common block bound.

For a scanned ring with Tables use ring_frame then install_frame on
that same A. Consequently OwnerWithDecode follows from the local
FixedSegment starting at A with exactly 1938936 blocks and 655385152
ordinary cycles left to the same Cut. Bind the charge's segment with
post Eq A to this continuation. On the cut-free halt side use
arrived_of_prefix on its prefix and peel against the given halt.
The resulting A has the same OwnerFrame, and both arrivals are on
the original execution. Starting owner_search at A thus avoids any
seek relation on the ring PC. Transport SameSalt by transitivity.
A proof that the pad is zero still requires its original value or a
subsequent zero store. Equality alone does not establish zero.

## A common charged endpoint suffices, without a second owner traversal

Use the same physical first seek A above. For budget purposes the
local goal is a state Y with Charge h A Y 1938936 655300207 and
either CallerExit at Y or Opening.SelectedReturn Y. Charge is
sufficient even for the empty prefix. The difference 84945 is exactly
selected_segment on log_layout, tail_code and the installed reject.
CallerExit takes Back.exit at cost 54, weakened to 84945. Bind these
to the charged endpoint and then to installation. This is a sufficient
condition for OwnerWithDecode even at visits with no reachable halt.

For successful paid executions, carry the actual arrival at the scan,
the reply steps and the original cut-free halt. Carry the decoder
steps too, by retaining the decoder witness inside launch_arrive. Peel
the same two prefixes to obtain arrival from the paying state to Y
and from Y to the halt. CallerExit.absurd rules out the failure
branch. Thus the semantic obligation needs only the selected case at
this same Y with both arrivals. It must give SameSalt A Y, the zero
pad at Y and a TypedSig that verifies under images2752. Compose salt
equalities and use selected_result. In particular this approach
does not assume acceptance on arbitrary well-shaped, unreachable
ring states. There is no need to invert a FixedSegment.closed into
an arrival.

To supply the charged endpoint by local transitions use a predicate
I b o X with remaining block and ordinary budgets b,o, initially at
A with the bounds above. At each X require one Charge h X Z c d
followed either by the endpoint predicate and c ≤ b, d ≤ o, or
I b' o' Z with c+b' ≤ b, d+o' ≤ o and b'+o' < b+o. A transition
may include a callback. Strong induction on b+o composes the
charges by trans and weakens both projections to b,o. In particular
a resumed callback is allowed to consume ordinary slack, while a
step consuming a hash block requires no additional ordinary decrease.

## Callback charge on the capped physical image

At OwnerPass.Ready l s and pad s < 14 put
C(s) = credit s + 30 slots s = 168 slots s + 12127 (14 - pad s).
Every callback admits a Charge to its actual outcome using one block
and o ordinary cycles, o ≤ 12295, and o ≤ 168 when not drawn, except
that the status-four caller exit only needs the first inequality.
This bounds cycles as well as the length of the stopped prefix.

Indeed enter's first 22 instructions cost 22. To port the last
20 after the first two, use Offers.subtract (which keeps the cost
equation) instead of Walk.remove. The packet costs 17 and query has
one block. On this exact answer state Capped.after_hash gives cost
at most 12200 and at most 73 when not drawn. For ordinary status,
ordinary_return returns a Moved of length k ≤ 25 but hides its
ordinary cycles. Compare its run against the first 15 steps of
continued on the installed image, cost exactly 15. If k ≤ 15,
subtract it from continued and obtain cost ≤ 15. Otherwise subtract
continued from it and apply max_cycles to the remaining at most ten
steps. In either case the cost is at most 55. The sums are 12294
and 167. A status-four exit uses refused_kept's actual 17 steps at
cost 17 instead. The hash and ordinary Steps prove the segment and
prefix at identical states, including that exit.

For an ordinary resume, cost o minus 30 (truncated) satisfies both
bounds of creditResume. Together with slots t + 1 = slots s this
gives o + C(t) ≤ C(s), also for o < 30. Any terminal return is
covered by Ready.reserve and positivity of slots. Initially the
callback reserve is at most 193369778 ordinary for 1150000 slots.
After reserving those blocks and cycles, the physical seek parts
have 788936 blocks and 461930429 ordinary remaining. No assumption
on random draw frequency entered this calculation.

## Separating local seek transitions from callback accounting

Fix the scan frame F and caller exit E (both predicates on states).
Let S b o x describe a seek or interior search checkpoint, excluding
callback costs. Initially b = 788936 and o = 461930429. Require only
the following rules on S with F x and pad x < 14. Run a Charge of c
blocks and d ordinary to v, returning one of

1. E v, with c ≤ b and d ≤ o,
2. F v and S b' o' v with unchanged slots and pad, c+b' ≤ b,
   d+o' ≤ o and b'+o' < b+o,
3. F v at a ready offer, unchanged slots and pad, same non-strict
   inequalities on c,d,b',o'. Identify its owner row by the link.
   Every Done with Resume restores S b' o' at its result. Every Done
   with tag one has SelectedReturn there.

The lifted invariant at total bounds B,O is the existence of b,o
with S b o x, F x, pad x < 14, b + slots x ≤ B and o + C(x) ≤ O.
Case 1 closes immediately. In case 2 use the exact lifted budgets
at the successor. Equality of pad and slots preserves C, hence total
strict descent. In case 3 compose cycleStep at v. A terminal return
is paid by positivity of slots and the bound on its charge. On
resume use exact lifted budgets again. One slot was consumed, so
strict descent holds even if the seek itself was empty. The initial
inequalities follow from FreshCounters. This proves Spends at the
lifted invariant, so the search proof is independent of the physical
callback costs. It leaves the search steps, preservation on resume
and selected records for the local invariant, plus SelectedCheck for
semantic acceptance.

## Block potential on the physical heap

Assign weight 2 to each internal record slot, 51 to each tip record
slot. This allows two blocks per record plus the 49-block menu
allowance at tips. It is an accounting rule, not a claim that every
tip transformation has already been connected to a menu trace.

For height h put N = h.count. Sum w(j) (capacity(s,j) - c(j)) for
1 ≤ j < 2N, where capacity is (limitAt - beginAt)/32 and w(j) is
2 for j < N, 51 otherwise. Use the A5 Live.Reserve.total convention.
An Update preserves every capacity by capKeep. At an append with
room, available says c(j)+1 ≤ capacity(s,j), so bump consumes exactly
w(j) by totalChange. An unchanged count vector preserves the sum even
if the cursor moved.

For a fresh installation, the rows starting at i = 1,2,4,...,N
have width i, with common capacity z from LogRows.caps. By FitsRows
either 2i ≤ N or i = N, so w is constant on that whole row. Sum
i (w(i) z) and recurse at 2i. The three installed totals are 592776,
542472 and 788936, respectively. The equality of capacities between
allocation and the actual first seek follows at offsets 0 and 8 by
the installed prior frame. For the ordinary rank pair the installation
with itself in LogRows.alike to get zero cursors, then apply vacant
and initialRank. The rank plus 40 per slot starts at most 430570489,
leaving 31359940 of the seek cycle allowance for cycle corrections.
The rank bounds instructions. Charging this same number of cycles
without checking the instruction costs would be invalid.

## Physical diagonal for Live.Seeking

Use the actual Paid index x, constructed from the given root success,
AtReturn.ret, owner_startup applied to its boot, AtReturn.start
rewritten by atScan_eq, and the current scan, selection and payment.
The paired invariant can start with the physical first seek on both
sides. No assumption of equality with the isolated initial state is
made. Build InitialPair by paired on the installation twice, with
alike for the zero cursors and heads_zero for both banks. Limits,
divisors, position and packet comparisons are reflexive. Recover
OfferAt at this seek by the ring fields 4328 and 4320 and the decoded
coordinates. The root divisor follows from rootAt. Use firstFixed on
each side, reflexivity for all MenuData fields, empty paired cache,
initialDirectory and initialResting. Both active roots come from the
same vacant proof. FreshCounters rules out zero slots. This gives
Seeking x (beginAt A) (fun _ => 0) ∅ A A 1, for the arbitrary
installed physical ring in the budget branch.

On the diagonal a waiting internal node has a single descendRun
of tests j + 12 ordinary cycles, zero blocks. Use its Kept proof on
both sides in Both.same, the pushed spine, and resting transport.
The complete memory equality and preserved stack transport the
failure frame, slots and pad. heapSame preserves the block potential,
rankDescend pays all ordinary cycles and gives strict descent.
At a full nonroot node fullMiss takes five ordinary cycles with
unchanged memory. Append the three actual installed miss_return
steps from the suffix at offset 55. Their output is the appropriate
owner caller with tag zero. Memory and stack give the same failure
frame. The rank floor pays the eight cycles. Neither case needs
a paired continuation nor an isolated query trace.

## Two budgets on the diagonal

For a diagonal Live.Seeking or Live.NewRow use the Live balance M
(rank or rank + suffix), the physical heap balance H above, and
the exact number s of callback slots. Use H and M + 40s + 39H
as lower bounds on the two budgets in S. Keep Held from the initial
physical seek on both sides. At startup the ordinary requirement is
at most 430570489 + 39·788936 = 461338993. Thus there are 591436
unused cycles. This choice gives a local allowance of 1989 excess
cycles for a tip append or 78 for a non-tip append, even when that
append uses fewer actual hash blocks than its weight. An ordinary
unmodified descent consumes none of this allowance. These are local
sufficient budgets; checking the actual charges is still necessary.

Factor the conclusion of LocalSeek at a specific state and budgets
as Turn. A Turn is monotone in its two input budgets: the witness,
charge and successor budgets stay fixed and the inequalities relax,
including strict decrease. Thus prove the active transitions only
at their minimal input budgets. For the empty-heap case obtain Held
from the count tables of the carried frame and FreshCounters. For
a waiting descent apply Held.quiet twice to the preserved memory.
Use the exact lifted bounds at the child to obtain strict descent
from the positive tests + 12 charge. For a full nonroot node use
the exit proved above. The remaining minimal-budget turns are
(i) tip with room, (ii) interior node paused on a recorded peer,
(iii) fresh row. The split is exhaustive by Resting at the current
index, and the root cannot be full or paused.

## One deep scan for both fresh and suspended rows

All FrameWord locations lie in OwnerPass.ownerRegion by the saved
word cases, the two pad intervals, CountCell.bounds and history_band.
So StableWords transports OwnerFrame given the new stack pointer;
its quiet projection transports Held, slots and pad. If a zero-block
Charge of d cycles takes s to u keeping slots and pad, prepend it
to a Turn at u whenever the ordinary allowance at u plus d fits.
Compose Charge.trans, keep the final branch and its budgets fixed,
and use transitivity on the two counter equalities. This also works
when the tail ends at an offer.

Use Deep.choose just once on the physical state. For NewRow use
Deep.fresh (19 + price cycles), for paused use Paused.restore and
Deep.suspended (tests j + 22 + price cycles). Both overheads are at
most 28. The Steps evidence is on the installed image and the
endpoint PC is outside the stop window by Outcome.dest. Use the
same Outcome on both sides. Its stable frame, the active output of
Both.scan, scanUpdate and heapSame give the needed transports
including an unchanged H. On no match, advance the cursor, use
Resting.exhausted and return to Seeking at the same j. ScanBalance.empty
pays the whole positive charge so the next Turn budget decreases
strictly. On a match, build MatchCut with the same source and result
on both sides. ScanBalance.hit pays the scan followed by rank - 40
at the match cut, with the other potential terms unchanged. Prepend
the charge to the match continuation. Thus the only remaining turns
are a nonfull tip and a MatchCut. No paired prefix is inverted to
obtain the physical cycles.

## MatchCut away from the indexed root children

For 4 ≤ j < h.count, pay the single physical owner match by
Charge of one block and 7 c(j) + 72 ordinary cycles. Retain the
installed Steps in pair_prep' (13 at cost 13), then charge HASH
at the actual packet, mkQuery 1. At the resulting state reply_new
supplies 33 steps at cost 51. Retain the slice_run and transfer
Steps projections in scan_new: the scan costs k ≤ 7 c(j) + 2
and the finish costs charge(x7) ≤ 6. The sum is the claimed bound.
All prefixes stop at the same states as their charges. This is the
owner version of the lower-layer nonroot_paid computation, using
the capped dispatch addresses.

Use the same physical MatchedRow twice in operands and tables.
There is only one call to the charged run. Its stored output and
TwinSpec give Sound.stored on both sides with identical twin index.
WriteAt.stable transports the frame, Held and counters. Move both
descriptors by Transfer.update. The existing deepReturn argument
now builds a NewRow at j/2 with the incremented count vector,
having popped the spine and updated the suspended cursor. By
chargeDeep the next rank plus suffix and 7 c(j)+55 fits in the
old rank minus 40. heapDebit gives exactly two units at this
internal index, hence a saving of 78 ordinary cycles pays the
17-cycle difference. One hash block fits in two and gives strict
descent. This leaves j=2,3 (indexed return) and tip with room.

## Indexed append on one state

At j=2,3 the physical child stops before the bucket append. Keep
physicalCall and the Steps projections in atInsert. The reply
costs 14 and the store head 32, giving 13+14+32 = 59 ordinary and
one block. Feed this same Pending twice to the Staged constructor;
the duplicate layout, fields and controls are equal by reflexivity.
For the append select one of both_appends' actual Steps paths
(i ≤ 2568, ordinary i). On the diagonal its Appended.left can be
used twice: construct Appended with equal end states by duplicating
the left equality in saved and miss. Thus the two copies of the
bucket table after the update are at one physical state as well.
No equality of the two existential path lengths is required.

At refusal use Pending.miss then the three installed miss steps.
At success save the end pointer with commitSteps at cost three and
use Staged.accepted for the updated IndexedPair. In either case
the total is one block and at most 2630 ordinary. The refusal
fits directly by the rank floor (even at rank minus 40). On success
chargeIndexed pays 2613 and leaves 33 before the new root rank.
Two units of heap potential were consumed, giving 78 auxiliary cycles
of which 17 pay the difference. There is a spare block and 61
extra cycles beyond the root allowance. The stack at the committed
state follows from IndexedRow.active and the stable words compose
through all three segments.

## Root handoff

The refusal case also needs one available block even though there
is no final inventory update. For each 1 ≤ j < 2*count, the total
through 2*count−1 dominates summand j by induction on the upper
limit (last index or earlier). The room test gives at least one
free entry, hence at least slotBlocks count j blocks.

Use the prefix rule for Turn with any nonnegative number t of
blocks. With slots and pad unchanged, a prefix (t,n) and a tail
Turn (b,o) give a Turn (B,O) when t+b ≤ B and n+o ≤ O.
Compose Charge, keep the same final witness, and use transitivity
of both inequalities and the strict decrease of the sum in the
checkpoint case. Apply this with (1,2630) to the successful append.

After popping the spine, j/2 = 1. Supply and resting frames
transport through IndexedRow.update. IndexedRow.root gives one
RootInput, so RootInput.prepare yields one physical 15-step run.
Use its off-cursor equalities twice in rootSelect. Its frame
persists by unchanged memory and stack, the hash count is unchanged,
and rankSame and heapSame transport the root budget. This leaves
rank at one plus 18 at the bucket head, with all slot and heap
credits intact. The next obligation is the bucket scan on a
diagonal RootBucket with the draw and n+1 < 2^21.

## Resuming a physical root bucket

Extend State by a suspended bucket. At return y let u be the
reloaded state. Require a physical Charge (0,19) y→u, StableWords
and stack at u, a diagonal RootBucket at u with the draw and small
row index. The budgets at y are heapBlocks at u and ordinary
computed at y with rank at u plus 37. This does not assume a
seek at y. Stable words preserve slots and pad, hence the prefix
rule gives this turn from the rank-plus-18 bucket turn at u.
Keep the latter as a separate Remaining obligation.

To implement that turn, run both_scans on two copies and retain
the first Steps path (≤14). Duplicate its Result, pc, empty and
next fields in Scanned, and obtain both suffixes from that Result.
For [] take the single four-step advance, duplicate the Write
in Moved and transport Evidence, Context, Directory and RootCarry
through the empty exit. rootEnd preserves rank and heapBlocks.
Enter the ordinary root seek, with strict decrease 18.

For a cons, offerSteps costs five more, giving ≤19. Use the
station, occupied roots, held tables, and nonzero count for Ready.
The continuation allowance at the offer is the same heap budget
and rank + 39 + 40*(slots−1) + 39*heapBlocks. Since slots is
positive, that leaves exactly 19 ordinary cycles for the prefix.
For Done and Resume, the callback pc excludes all other exit
constructors. Apply creditResume with cost parameter zero to
recover pad < 14 and the slot debit. Preserved.callback yields
Held. Duplicate the same Done and Resume in Reach.next from
Reach.start, so Evidence.reach, Context.reach, Directory.reach,
Resting.reach and RootCarry.reach give the next RootBucket.
The Restart.active run witnesses the 19 reload steps. rootPath
preserves the heap and rank to that reloaded state. With slots
decreased by one the suspended checkpoint fits with two cycles
spare. The physical callback itself is already charged by
LocalSeek.lift. For selection use Evidence.hit and the physical
owner route and records at the offered state, then selected_iff,
OwnerFinish.returned and OwnerFinish.ready for SelectedReturn.

### SelectedReturn without the earlier sibling list

The local-turn inputs suffice even for a Ring not supplied with
the earlier handoff history. The intermediate assertion is only
SelectedReturn. In SavedSlots.route use just the index and path
fields. Recompute the index from Paid.paying, the answer at 4160
and the given 310-step decoder via the attached equalities, as in
Launch.ownerRowWord. Ring.fields carries 4368 and Ring.cursor
gives the owner cursor at 0x1908. AtSeek.fields and AtSeek.saved
carry these two words through installation. Held.left preserves
both at the offer. Header.of_seek uses Ring.table through storage,
then Header.move along Held.left. This supplies every field of
OwnerFinish.Route using the offered Pair and Linked. MenuLinks.opening
gives Records. On x10=1 use Done.selected_iff and the returned
and ready lemmas, with PathWire.total, to package SelectedReturn.
This proof does not imply Typed, which still requires the actual
earlier sibling witnesses and the range checks on the successful
execution.

## Metering the physical owner tip

Retain the existing good path of length n and attach Charge with
b blocks and n+d ordinary cycles. Compose by adding all three
indices and reassociating the ordinary sum. A pure Steps segment
of length n and cost c uses b=0 and d=c−n since Steps.le_cycles.
Weaken either upper bound as needed. For a chain Path with exactly
one request, strengthen Chain.single by retaining the request's
one-block equation and c = c_before + c_after. The induction
adds ordinary costs on the zero-block side. Chain.sameCall then
identifies the prepared site. Transfer the two Steps runs with
Walk.ownerSteps, preserving their costs, and use the installed
ECALL in FixedSegment.hash between them. Its stopped prefix is
the very same good path, with n ≤ 1+c.

This gives chain start (44,1,2) and unary (25,1,2), in the order
(length,blocks,excess). Check and exit have zero excess. Induct
on remaining degree iterations n: tail has (steps d n,n,2*n)
by mark_price, hence a full chain (243,8,16). A quarter test is
(11,0,3) from 1/1, 8/11, 2/2. Its cold arm adds (15,0,0) and
one chain. Thus each quarter uses at most 8 blocks and 19 excess.
Two quarters plus half init (9,0,0), join (11,0,0) and one chain
give 24 blocks and 54 excess. The hot branch uses neither.
Side test (12,0,3) and advance (4,0,0) bring one side to 24
blocks and 57 excess. Setup (29,0,0), both sides and the root
(23/23, one single-block call, 26/29) give 49 blocks and 116
excess. The final tip resume has no excess. All original cache
inclusions and length inequalities are unchanged.

On identical starting states the two good prefixes of common
length have identical endpoints by evaluating both Prefix
equations at k=0 and projecting the state. Thus the updated Book,
Extended and OwnerWalk are diagonal. Obtain OfferAt at installation
from the two ring coordinates and transport through Held. Apply
tipTest once (six ordinary), then the metered Book.tipRun. The
original rankTip covers length including the six tests. heapDebit
gives 51 blocks and 1989 auxiliary cycles, enough for 49 and 116.
The returned parent is fresh by the same spine pop and update as
tipReturn. Thus this checkpoint decreases strictly. Combined with
fromTip and onSelected this gives LocalTurns on every installed
Ring without a Front or any second run assumption.
