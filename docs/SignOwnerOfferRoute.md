# Owner offers during a paid visit

[SignOwnerOfferFrame](../src/SignOwnerOfferFrame.lean) connects the
loaded visit to an owner offer. `VisitData.offer_ready` transports
the state base, control pointer, saved link, decoded fields, counters,
bitmaps, and additional scan data along the preceding search. The
owner draw uses the existing width-54 table in `VisitData.Data`.
Its scratch area and refusal counter are disjoint from the stored
counts, saved HT3 heap and high data. `Issued.fewer` proves that
the 32-bit offer count decreases by one without wrapping.

## One offer

[SignOwnerOfferRoute](../src/SignOwnerOfferRoute.lean) runs
`VisitData.OfferReady.dispatch` from the actual offer instruction.
The identity of the tree is checked by the return link for the
decoded height. Child bounds are required only with credit available.

| Condition | HASH blocks | Continuing result |
| --- | ---: | --- |
| No remaining credit | 0 | Owner retry |
| Last offer declined | 1 | Owner retry |
| First-pass twins veto a selection | 1 | Owner retry |
| Declined with remaining credit | 1 | Resume search |
| Selected without a veto | 1 | Opening handoff |
| Screen requests a stop | 1 | Execution closes |

A retry may also close at exhaustion. A continuing retry records
`(p,.owner)` and the current digest on the tape. Each `Declined`
case retains its charged path and the actual reason for the miss.
`Issued.finish` and `Declined.finish` apply directly to results
already reached by a preceding traversal.

## Repeated offers

[SignOwnerOfferLoop](../src/SignOwnerOfferLoop.lean) bounds repeated
callbacks using the remaining count at the start of each search.
`VisitData.OwnerLoop.Search` supplies a path to the next offer or
miss and accounts for all work between offers. This includes any
menu and combine calls. It also establishes that the work leaves
the count intact and reestablishes the chosen search invariant on
a resume. `loop` adds the remaining offer count to the search budget.
Each resume consumes one credit, so no independent bound on the
number of resumes is needed.

The continuing endpoint is either a fresh scan after an owner retry
or the actual selected response, including its child pointers, at
the opening handoff. The inter-offer search and successful opening
remain separate obligations.

## Second-pass root scan

[SignOwnerBatchLoop](../src/SignOwnerBatchLoop.lean) discharges the
inter-offer search for the root's second pass. Starting at a
`Batch.Ready` cursor, the checked scan preserves the count and all
memory while looking for a candidate or taking the miss branch.
A declined offer with credit left restores a valid scan cursor.
`OwnerLoop.batch` therefore needs only the current number of offers
as its block allowance. The first-pass search and transitions into
a valid second-pass cursor remain separate.

## Initial offer credit

[SignOwnerCredit](../src/SignOwnerCredit.lean) proves that every
execution of the stated setup length for the recorded height
leaves 722,181 in the low 32 bits of the control word at `0x100010`.
The proof follows the dispatch, call, setup store, frame rows and
final jump. Determinism of ordinary steps identifies the result
with the state already carrying the initialized heap.

[SignOwnerFunded](../src/SignOwnerFunded.lean) proves
`Ring.seek_funded_inputs` from the ring copy, menu clear and owner
setup. At the first seek the credit, search state and preserved
packer inputs all refer to the same execution. `Ring.first_funded`
continues through the first descent and the 49-block cold menu call.
The resumed owner has 722,181 offers left.
This bound covers callback hashes. Further menus and combines
use a separate budget.

## Paid visit continuation

[SignOwnerOfferClose](../src/SignOwnerOfferClose.lean) provides two
entry points. `OwnerLoop.finish` accepts an arbitrary first visit and
uses the credit read there. `OwnerLoop.from_ring` starts at the ring
entry and only asks for plans at a first visit with the verified
722,181 credits.

A plan supplies a search invariant, its starting budget and a proof
that search plus outstanding credit fits in the remaining allowance.
An owner retry must match the paid model. After a selection the plan
must establish the opening continuation with the actual HASH reply
and child pointers. Both obligations receive a checked path from
the beginning of the paying visit, with its measured block count.

`OwnerLoop.remaining` combines these plans with the lower-call
obligations to give `VisitData.Remaining`. The lower leaf and search
proofs, first-pass owner search, budgets, retry correspondence and
successful opening are still required.

## First-pass steps

[SignOwnerProgress](../src/SignOwnerProgress.lean) reduces the owner
search to a finite sequence of individual segments. For each segment
`Progress` demands a checked piece with one of three outcomes.

* Reach the offer or miss instruction, with the candidate validity
  and resumption facts needed at a paid offer.
* Enter the second pass with a `Batch.Ready` cursor.
* Continue the first pass with a strictly smaller natural rank.

The rank permits zero-block control paths. A new rank is allowed
after a paid callback because the offer count has decreased.
`Progress.search` composes these pieces and runs the second-pass
scan whenever its cursor is reached. `Plan.of_progress` selects the
correct tree from the decoded height. The initial invariant, segment
proofs, accounting bound and both terminal obligations remain inputs.

## Starting after a longer prefix

[SignOwnerPrefix](../src/SignOwnerPrefix.lean) lets a caller start
the loop after a checked prefix from the first initialized seek.
`funded_seek` certifies the ring charge and loaded offer credit.
`Prefix.first` supplies the 49-block first menu case.
`Prefix.of_frame` accepts a longer piece that retains the control
words, state registers and visit data. That piece and its frame
proof must be supplied for any other starting point.

`from_seek` passes the plan both the prefix path and the entire
paying path. It subtracts the exact ring charge and the actual
prefix charge. For example, with a 99-block prefix allowance the
combined ring and prefix bounds are 780,242, 794,073 and 807,392
for heights four, five and six respectively. Offer hashes are
accounted separately.

## The first pair on a paid path

[SignOwnerPairVisit](../src/SignOwnerPairVisit.lean) applies
`Prefix.of_frame` to [the actual pair return](SignMenuRoute2752.md#next-seek-after-the-first-pair).
`Prefix.pair` verifies the two cold calls, the first comparison,
the optional parent HASH and the next draw under a single
99-block allowance. The link, offer count, state registers and
retained scan data all survive this prefix.

`PairVisit.position` identifies the next seek. The first-pass
registers are restored. The new frame is either the first
owner's frame with parent step two or the sibling subtree
with grandparent step one. The visit retains the checked path
from the paying state and a separate path from the original
root seek. Its offer count is still 722,181.

`from_pair` charges the measured prefix once. `remaining_of_pair`
reduces the visit to `PairDuties`, including lower-call work,
retry correspondence, pricing and an owner plan from this new
draw. The owner plan may use `Plan.of_progress`. Later first-pass
steps and the selected opening remain obligations.
