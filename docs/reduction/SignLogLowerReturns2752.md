# Lower returns from three synchronized runs

This note targets A5.LowerReturns on astra-w19-a5-shared at
78148a72f. It separates the construction from its two projections,
reportsAtHash and LowerReturns.product. The remaining execution and
startup lemmas are listed at the end. No earlier prefix needs to be
rerun under a different oracle.

## The three starts

Fix launch, entry and then an arbitrary f. Write P = x.p, B = baseAt P l
and C = chosenAt P l. Use three lanes in the following order.

| Lane | Start | Row used to descend the selected heap | Required output |
| --- | --- | --- | --- |
| physical | s | P | Report, Preserved, TopBank, selected fields |
| base | start x.v B y l | B | exact trace and a result at resultPC |
| chosen | start x.v C y l | P | Selected and SameCells on success |

At HT0 these places are (0,P.2) and P respectively. At HT1 they
are (0,0,P.2.2) and (0,P.2). At HT2 they are (0,0,0,P.2.2.2)
and (0,0,P.2.2). The chosen lane has the same current row and cursor
as P. The base lane may descend a different row. There is no reason
to equate the two resulting targets.

Start the physical lane at entry.req. Keep the historical prefix from
u to s out of the trace and out of the cost. On HT0 and HT1 use
Entry.revealCall twice. The four ordinary instructions leave all words
except 0x18f8 unchanged. The installed target is word y, equal to the
physical target by entry.target and BitVec.ofNat_toNat. For HT2,
entry.prior gives s = w. Use the isolated top walk from decode through
the call. The target is the opposite leaf value modulo 55304. The
argument y = 0 does **not** imply the target word is zero. The startup
comparison must preserve the two limbs at the saved sibling address
for the common top row, through both decodes. Apply HT3.Output.target
on both sides. HT3.Children alone proves pointer validity and cannot
replace this value equality.

Besides SameCall, keep each lane's stack, saved link, PathData.Table,
count tables, row word, cursor, top index bound, target and pad.
Use entry.req and entry.counts on the physical side. For each isolated
start take counts from the first scan, the immutable path table from
x.front.high and the row words from Stores.A5.synthetic. The pay,
decode and install stores are outside the tables. Transport each field
through the quiet prefix using its actual frame. A model lane does
not need a physical Request with x.old and its retry counters.

## Fix one builder result before comparing the other two

Open the proof of builders in SignLogA5Triples2752 once for the
physical lane. Retain the result of buildOne. Run buildOne on both
model calls, using the same f. Compare each against that fixed physical
witness by installedQueries and agreement, using SameCall.tree and
SameCall.seed. This gives one ordered list Q of permitted queries.
Select I.tree from physical x11 and I.triple from the physical builder
memory. For i < leaves l and k < 9 the stored triple words agree in
all three lanes, including the short final group. The three high
flags have value below two. Shared only identifies these in-range
coordinates. If using inputsOf, apply inputsOf_congr, which normalizes
the unused coordinates. Do not infer equality of two arbitrary Inputs
from the bounded tests. Two independent calls of SameCall.build would
also require identifying the physical witnesses before joining them.

For the physical Builder.cut use Leaf.requestBanks with entry.top and
entry.current. This gives TopBank, incomingBank and nextBank at that
builder's actual result. The incoming buffer survives because the
builder writes the selected layer's buffer. The new buffer is obtained
from the executed leaf and its conditional suffix. At all three exits
keep the return link and stack. Use startSeek in each lane with the
common Source. Retain the quiet setup, the initialized counter at
0xb2010, Shape, the empty heap H₀ and L₀. Clear both child head
tables. Keep the whole pad word at 0x18f8, initially zero.

## One search, one callback, and induction

The induction parameter is the common remaining slot count. At a seek
keep the following data together.

* A common logical heap H, ledger L and input I, with the three AtSeek
  realizations, Shape, the accounting invariant and the record facts
  below. Veto is a field of H. All three counts are positive at seek.
* Three Environment proofs. In particular each lane has its own
  count-table proof. Keep the pairwise Side equalities against the
  physical lane and pad < 14. The full pad word determines refusals.
* A Preserved frame back to each lane's call and a BankFrame back to
  the physical builder exit. Keep the three remaining costs separately.

For Side, the digit word at 4328 + 8·parent.idx reads the common parent
coordinate. The packed parent uses shifts 37, 28 and 19 for HT2, HT1
and HT0. Equality follows by shifting the common tree word a further
9, 9 or 10 bits respectively. Do not compare all of mem[4320].
The other three fields are the target just proved, the pad and the
offer count. These survive search by Safe, the separate pad equality
and Transfer.slots_eq. The coordinates also prove I.tree.toNat =
treeNumber P l, fixing the address used by heapAllowed.

Apply taggedSearch with common c = ⟨H,.seek,L⟩ and f. Both model
searches have the physical first stopped index n. If one index were
smaller, its stopped phase contradicts the other's strict earlier
nonstop property on the identical iterate. Consequently all lanes
have exactly trail l I f c n, the same final heap and ledger, and
the same discriminator. A miss has active ≠ 1 and a hit has active
= 1. The trail is permitted by taggedSearch. Use the actual prefix
length in each lane. For the next round retain the updated invariant
and the hit ledger after charging the consumed root link.

At a miss follow the quiet zero return. At a root hit use RootHit.jump
and Same to reach the offer. RootHit.same fixes x17 and x18. The
occupied records and Side give query_eq. The parent coordinate and
packed parent give the row permission for this packet. Handle the
empty counter arm before taking a callback. Otherwise append the
singleton query in all lanes, take the same answer f q and use
status_eq. Use decision_return with the decision witness, splitting
on the **internal** status before forgetting it.

* Internal four takes the 17-instruction refusal path and returns
  x10 = 0. Keep Decision.back.frame and the final unchanged memory.
* On the other arm retain status ≠ 4 in addition to Completed.
  The ordinary return analysis then excludes Back 4. Apply offer_sync
  pairwise, using the common veto. A zero return terminates all lanes.
  On one retain Children, snapshot and the pre-return occupied heap.
* On resume, use again_seek from the original hit witness. The root
  cursor already points past the consumed link. The low count decreases
  by one and remains positive. Done.debit and Completed.pad restore
  Side. For the pad unfold refusals at the same target, pad and answer.
  Equality of the status alone would merge two distinct zero cases.
  Use again_bonus to maintain the strict pad bound and recurse on the
  smaller count with the restored realizations.

In each arm compose the actual Prefix and TracePrefix witnesses.
The order is builder Q, then each trail and its optional offer,
then the recursive suffix. Empty ordinary continuations add no
queries. The proof never changes f between lanes or rounds.

## Preserve the physical values needed at selection

Strengthen ChildSlots by quantifying over each occupied slot k of
each nonroot frame j. Require the two value limbs to encode a natural
below 131·2^120. At a tip require the tighter limit
131·2^(64 + Tip.bits l) and left = truncate32 k. The empty heap
satisfies these assertions. An insertion into a tip has nonce equal
to its old length by TipAt.nonce. In Tip.high the low part is below
2^bits and the upper part is a remainder below 131 shifted by bits.
Their bits are disjoint, so adding the low 64-bit limb gives the
claimed bound. For pairRec use the same argument with TopHash.high
and 56 bits. Flagging and linking edit neither limb nor the left
word. The child indices for a fresh internal cell come from the
two occupied operands. Seek, cursor writes and advances preserve
the lists, and an unsuccessful append adds no cell. Induct on
the tagged steps before projecting away the real step witnesses.

Follow the root pair down twice, once for B and once for P.
At each internal node ChildSlots supplies both occupied children.
Read their addresses from the two halves at offset 16. Frame indices
halve on the upward path, so induction from the root gives a Trail
for either requested row. Transport through the offer and return via
the high-address frame and snapshot. At each chosen-path level the
two runs realize the very same logical record. Combine the equal
32-bit child halves to obtain the 64-bit link equality of SameCells.
Use the opposite tip's two limbs at level zero for its lo and hi
fields. This is equality only on the selected path. The digit bounds
come from the successful screened callback.

For the physical row the opposite tip is bounded as follows.

| Layer | Tip bits | Nonce bound | Opposite value bound |
| --- | ---: | ---: | ---: |
| HT2 | 55 | 8 | 131·2^119 |
| HT1 | 55 | 3 | 131·2^119 |
| HT0 | 56 | 8 | 131·2^120 |

The schedule gives these nonce bounds for every tip, including both
depths of HT1. The 32-bit nonce round trip is exact. Each higher
sibling uses the general record bound, giving LowerSiblings.
For sourceBounds use incomingBank.marks at the physical result and
the preserved top index bound. Preserve all three banks from the end
of the physical build through setup, search and every callback using
the tight list ends in SignLogRetryBanks2752 §4. Preserved alone
omits the banks. Keep TopBank even on zero and nextBank on selection.

## Project and charge

On zero return the physical Report and the base resultPC zero prefix
with its exact trace and four steps left. On one form Selected on
each model from its own prefix, resultPC, tag and Inputs. Use B for
the base path and P for the chosen path. The physical Picked witness,
the bounds above and SameCells finish AlignedAt. Apply End.pre and
End.report with the accumulated physical frame, retaining Preserved.

Use the accounting of SignLogHeapCaller2752 §§3–5 on each actual
search witness. The callback trace has length at most one. Apply
priced_steps and the recurrence of SignLogIndexedOffers2752.loop_steps
at the synchronized callback. Its ordinary allowance is 206 + bonus
and its step allowance is 207 + bonus. Using the coarser 12244 here
would not give the required tight bound.
For recursion pay the bonus by the drop in reserve and consume one
slot. On termination use last_bonus. Thus the loop costs at most
b + o + 207·slots + reserve. With pad initially zero, reserve is
14·65536. Apply initial_slots and ceilings exactly as in counted_steps
to obtain Offers.blocks l + Offers.ordinary l including setup.
Add 4 + leafSteps l and apply request_room to leave Retry.allowance
P l inside reportSteps l. For the model runs add the isolated lead
separately and use their own path allowance, or four steps on zero.
The largest report bound is 721000000. Entry.topCall at be9d078e6
bounds the isolated HT2 lead by 5523 steps. HT1 and HT0 require only
four. Even the conservative sum 5523 + 721000000 + 684·9 + 682
fits inside CYCLE_LIMIT. Never infer a prefix price from another
lane's trace equality.

For W8 set f = rowHash x.p .ht0 ref and apply reportsAtHash to
the resulting LowerReturns. Keep entry.req beside it. This yields
the prefix and query coverage and the chosen endpoint equality for
report_cut and path_target. Reached.first only supplies the antecedent
about the base. For the unprojected physical visit set f = x.h
and use LowerReturns.product instead.

## Outstanding proof interfaces

This is a construction plan with explicit obligations. The current
taggedSearch conclusion alone discards the caller frame, slot facts
and callback credit. Strengthen its induction as above. The isolated
startup needs counts, table and the HT2 saved payload comparison.
Both model leads need their row and cursor facts beside SameCall.
The charged recurrence needs the actual Ledger bounds and the
BankFrame extension through the lower heap. These are dependencies
of the construction, not consequences of reportsAtHash. Consumer
integration remains separate.
