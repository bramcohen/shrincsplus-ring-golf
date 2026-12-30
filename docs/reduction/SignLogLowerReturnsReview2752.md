# Review of the lower return construction

I compared `SignLogLowerReturns2752.md` at `1493d070bd` with
`SignLogA5Projected2752`, `SignLogA5Returns2752`, and
`SignLogMatchedReturns2752` at `78148a72f5`. The projections check out.
The construction is conditional on strengthening the execution lemmas.
Two particularly important strengthenings concern the same callback.

## What projects

Fix launch and entry before quantifying over the oracle. Only the
suffix starting at s is executed with f and charged to the physical
bound. Retain entry.req with its original old state and decoded state.
Write P for x.p, B for baseAt P l and C for chosenAt P l.

* On zero, forget the base trace in AlignedAt. Keep the base prefix,
  result PC, zero and four steps of room. No chosen endpoint is needed.
* On one, use Selected with start and path places (B,B) and (C,P).
  Instantiate both query lists in reports_of_matched by the one list
  qs and use the identity on membership. SameCells goes **from the
  chosen endpoint to t**, with the chosen pairs. Base pairs can differ.
* In both cases the physical prefix, Report and price are precisely
  the other arguments after entry.req. This verifies reportsAtHash
  also for the HT0 row oracle. A premise about reaching the base still
  belongs to the consumer.

The reverse implication is unavailable from these projections. For
LowerReturns.product specialize the original witness at x.h. In
particular preserve TopBank even on zero, heapAllowed, the base trace,
and on one nextBank and physical Picked, sourceBounds and LowerSiblings.
A physical TracePrefix is useful internally but absent from the target.

## Initialization and synchronization

The row and cursor formulas in SignMenuRoute2752 agree for C and P.
The current row of B can differ. The tree shifts 28, 19, 9 followed
by 9, 9, 10 give the callback shifts 37, 28, 19 in HT2, HT1, HT0
order. The digit at parent.offset is separately required. Equality
of the shifted tree does not identify the whole packed place.
For HT2 start ignores y. The saved payload equality is essential.
The later snapshot `accb2d352c` supplies Paid.hasCounts and
Entry.topTarget in SignLogA5TopTarget2752 for either model given
its HT3.Output. Carry each lane's table, stack, row, cursor and
other Attached.Inputs fields separately through its startup frames.

Factor the private buildOne argument inside SignLogA5Triples2752
so both comparisons use one physical exit. Bounded agreement supplies
a shared source on the used coordinates. Extending a triple function
differently at k = 9 preserves every test with k < 9, so normalize
unused coordinates before claiming function equality.

From common I, H, L and f, two taggedSearch witnesses have the same
first stopped index. The smaller index would be stopped and strictly
before the other's first stop on the identical iterate. Thus the trail
and final logical configuration agree. Keep the physical and model
costs separate. Preserve the caller frame, bank frame, slot invariant
and charged ledger through the step induction before existentially
hiding the sequence of machine states.

## Callback obligations

1. The right disjunct of decision_return only says Completed.
   Its Done.exit type admits Exit.stop at status four with Back 4.
   Hence case analysis on the displayed disjunction alone does not
   exclude this constructor. Strengthen the right disjunct to
   `status (parent l) s a ≠ 4 ∧ Completed (parent l) s t a`.
   The negative branch of the existing by_cases already has the
   first conjunct. The positive branch keeps its 17-step zero return.
   Thread this distinction through conclusion. For synchronized
   resumption use the actual refusals update, since two equal zero
   statuses need not describe equal changes to the pad.
2. priced_steps existentially hides the decision and returns only End
   or Again with the slot equation. Applying it afresh after choosing
   synchronized exits does not give a price for those witnesses.
   Retain the decision, strengthened return split and corresponding
   frame in the construction using priced_enter, afterAnswer and
   return_cost. Project the old estimate from that same construction.
   Alternatively prove uniqueness up to the callback boundary first.
   On resumption retain the consumed root cursor and charge its link
   exactly once.

## Ragged descent and bounds

For a row r put d = Lower.depth l r and v = Lower.route l r.
The selected tip frame is J = 2^(d+1) + v. The three cases are

| Rows | J | LowerFrames.leafIndex l J |
| --- | --- | --- |
| HT0 or HT2 | 512 + r | r |
| HT1 below 960 | 1024 + r | r |
| HT1 from 960 to 991 | 512 + (r − 480) | J − 32 = r |

This uses SignLowerTipIndex with HT1 cut 1024. In particular
r = 960 selects frame 992. At level j the selected frame is
floor(J / 2^j), starting at 2 or 3 for j = d. Its parity is bit j
of v and the parent is obtained by halving. All positive levels
are internal on this path. At level zero the sibling is also a tip
because every tip interval starts and ends on a pair boundary.
Thus the schedule capacities give strict nonce bounds 8, 3, 8.
The 55, 55, 56 bit high parts give the stated opposite tip bounds
after adjoining the low limb.

This proves the index arithmetic conditional on occupied children.
Carry both occupied pointers for each internal record and the root
pair. Read both halves at offset 16 to get a full word equality,
then transport through the actual callback frame and snapshot.
Root register equality alone gives no sibling limb equality.
Use the tighter list ends of SignLogRetryBanks2752 section 4 for the
bank frame since the generic Preserved region omits those buffers.

The advertised recurrence uses 206 ordinary steps plus bonus and
at most one query per callback. Each resume removes one slot and
pays the bonus from the decrease in reserve. Termination uses
last_bonus. The initial reserve is 917504. Subject to the charged
ledger and setup bounds, request_room then gives the physical price.
The separate conservative model sum is 721012361, below 4416150000
and hence within the cycle limit. These arithmetic checks leave the
machine frame, occupancy and simultaneous price proofs open.
