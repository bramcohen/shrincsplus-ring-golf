# Owner termination for arbitrary hash replies at 2,752

## Approach

Fix the installed image, a hash and the paid visit. Start after
[the ring and installer](LogCapOwnerStart2752.md). Prove termination by
following the actual heap slots and control words. This handles visits
that never realize a successful list. It uses no probabilistic premise
on hash replies, bucket loads, duplicates, or the existence of a winner.

The success comparison in [ChildInsert](SignLogCapChildInsert2752.md)
has a different postcondition. It can continue to use good lists,
matched labels, and stopped prefixes. Its physical addressing, frame
and cache proofs transfer to this argument up to the points where they
require uniqueness or a scheduled next result. In particular a prefix
alone does not give the charged execution needed here.

## Estimate

For each depth d from 1 through H let c be the capacity of **one**
frame at that depth. Sum 2^d c to get F and keep its final summand L.
For d ≥ 2 sum 2^(d−1) c² and 2^(d−1) c(c−1) to obtain Q and T.
These are the capacities of partner tests and deep twin comparisons.
There are I = 24500 indexed slots, M = 1150000 offers, and 14 possible
draws. The following bounds include unsuccessful production.

    blocks   = (F − L) + 49L + M = F + 48L + M
    ordinary = 4Q + 7T + 2560 I + 764 F + 2630 L + 206 M + 65536 × 14

| H | F | L | Q | T | blocks | ordinary |
|---|---:|---:|---:|---:|---:|---:|
| 4 | 54916 | 9856 | 23224848 | 23209640 | 1678004 | 623781480 |
| 5 | 56420 | 8768 | 21600368 | 21584408 | 1627284 | 604194552 |
| 6 | 63620 | 13504 | 21918688 | 21899128 | 1861812 | 625627352 |

Even the independent maxima with T weakened to Q fit the walk's
1938936 blocks and 655300207 ordinary, with 77124 blocks and 15168175 ordinary left.
The [arithmetic check](scripts/LogCapOwnerMeter2752.py) evaluates the
three rows and the local inequalities. It does not check code windows.

## Proof

### Start and retained state

Use the original Ring request together with the installer witness.
Keep the paid state and decode so the row word at 4368 can be read
from the same decoder via `PathWire.owner_words` and the image
transport in `SignLogRingCompared2752.lean`. Keep the Ring cursor at
0x1908 and `Ring.table`. By `Route.owner_cursor` it is the destination
for k = ownerStart(profile p). Thus k ≤ 32 and k + H = 36 by
`PathWire.owner_room` and `PathWire.total`. Use `PathData.Table.owner`
for the path divisors. This information is needed even when the
predecessor charge is already known. An arbitrary input to the ring
program need not have these properties.

Take `ready.fields`, `ready.saved` and `ready.retry` through setup,
then preserve 4368, 4376, 0x1908 and the high table through the walk.
The call state has zero at 0x18f8 by `Dispatched.tree`. Its installer
preserves that word. Use that same existential witness to prove PAD
zero at search entry even if the stronger installation witness was
obtained separately. Keep the saved link, x2, x3 = 0x100000, root x6,
pass zero, position, packet ports, and the debit word. The controller
starts with M. The seed and log extension and the count table give
`OwnerStart.Retry`. Its counts include the owner split table.

Preserve every address in `OwnerStart.saved` on returning to the
caller. The scratch and output ranges excluded by the callback are
[0x100010,0x100070), [0x4000,0x4060), [0x42000,0x420a8),
0x18f8 and 0x2008. None meets the saved set. Menu writes use their
own scratch beginning at 0x1928, the packet, the live cache below
0x100000 and the new slot. Heap writes use the control area, frames,
directories and records below 0x800000. In each case keep the high
table, the bitmap, the gap containing the log, the count cells below
0x40000, the pack pads, root words and saved retry fields by the
corresponding frame. Restore the ports on a continuing edge only.

### Physical invariant and the first incomplete request

At a cut store occupancy n at every nonroot frame and require
END = START + 32n, 0 ≤ n ≤ c. The immutable layout fixes all starts,
limits, parents and moduli. Store the actual two child pointers on
each occupied internal slot. They point into the two occupied child
prefixes. At a tip retain the two menu links, the selected half's
quarter links and the adjacent links required by `OwnerFinish.Records`.
The proof of `CacheOK.opening` in
`bramcohen/w8-child-insert`, `src/SignLogCapChildOpening2752.lean`,
builds the links before using the bound on HT0 marks. Project the
links directly. The execution of the opening accepts arbitrary marks
and nonce. The full `Opening` predicate with `Choices` is unnecessary.

Represent every suspended nonroot join by STEP n and either an idle
cursor or an offset r in the current opposite prefix. Its two child
lengths before a draw are ceil(n/2) and floor(n/2). After a supplier
returns, exactly the side selected by parity is one longer. The other
prefix is frozen until advance. Preserve all other dormant frames
and the spine of pending suppliers as in the lower meter. This is an
invariant of positions, independent of label equality.

A nonroot full test branches straight to the common miss. It neither
increases END nor resumes a caller. Otherwise a tip executes one menu
and the ordinary save. At an internal frame test successive opposite
slots. Increment r on each test, including the matching test. At a
match save the cursor, orient the two existing addresses, hash the
pair, and fill the reserved parent slot. A later request at this
frame starts at the saved suffix. If r reaches the opposite length,
including the empty case, increase STEP and reset CUR. The completed
test count is floor(n/2) ceil(n/2) + r during the batch. At advance
the added product difference is the size of the opposite prefix.
Thus no partner pair is retested and Q pays even for a partial last
batch. The next fresh descent either returns a child or ends the
entire walk. A full test cannot cause repeated calls to the same
exhausted child.

For a deep save, scan up to n older entries. On equality the old
and new flag halves may both change, and x26 may become one. Keep
their other halves by the disjoint word-store equations. Neither
the links at offsets 16 and 20 nor the tag at 24 changes. Save the
new slot and advance END on both paths. Charge at most seven per
older entry and place the final compare/exit in fixed work. Sum
n = 0 through c−1 in every depth ≥ 2 frame to get T. No later
transition needs x26 = 0. Carry its actual value through the save
and the callback snapshot. A veto ends the walk.

### Indexed children and the root

Maintain the two physical directories as linked lists of occupied
slot addresses grouped by the installed tag. Initially the clear
makes every list empty. For the new slot set the terminal link to
zero and visit the prior chain. Compare both limbs. Equality branches
to miss. Each unequal visit decrements the bound initialized to 256.
If it reaches zero, miss even when the next link would have been
null. Otherwise continue through the next link. Null before exhaustion
links in the new record, advances END once and preserves all other
lists. Thus the length bound of 256 on a committed chain follows
inductively. No hypothesis on the length of a proposed chain is
needed. On either miss charge the pending slot once, then stop.
In particular there are at most I attempts. The helper takes at most
ten ordinary per unequal visit and eleven further instructions
including the return, as in the indexed append bound 2571.

At the root keep STEP parity and either a fresh supplier request or
the address of the next link in the opposite chain. Follow exactly
one link per offer, with no scan through unrelated entries. The
opposite chain remains frozen across the callback. The zero link
advances the root batch and resets CUR, with no offer. A new supplier
creates at most one such batch. Charge the first orientation or
empty test to its indexed attempt. Charge a resumed orientation or
empty test to the preceding callback. This avoids a factor of 256
on every root insertion. There is no return to a second list.

### Cost of the physical transitions

Count actual instructions between cut points. Use a segment with one
block for each issued one-block ECALL and its actual reply, and an
ordinary Steps segment for each interval between calls. A register
or memory update at a cut is the output state of the preceding
interval. Do not count it again. For table lookups and loops use the
following decomposition.

* For a tip use the menu branches in `bramcohen/w8-child-insert`,
  `src/SignLogCapMenuBack2752.lean`, through the return to the
  ordinary twin search. Outside the chains the entry takes 7 + 22
  instructions. Each of the two sides uses 12 + 4 around a possible
  fill. A fill uses 9 before the two quarters, at most 9 + 2 + 15
  for each quarter excluding its chain, then 11 outside the half
  chain. A hot quarter skips the 15 and that chain. A hot half
  skips the whole fill. The root takes 50 including the HASH. Thus
  there are at most 255 instructions outside the at most six chains.
  Charge these at four ordinary each, a safe overestimate even with
  the root HASH charged separately. Use `MenuChainRun2752.lean`'s
  actual chain price of eight blocks and 259 ordinary, transporting
  the same steps onto the log image at the chain windows. This gives
  at most 49 blocks and 2574 ≤ 2630 ordinary. In particular this
  argument bounds nonchain work separately on each branch.
* The initial cache proof needs only keys with owner below 2^H.
  Each active tip frame has owner j−2^H at offset 40 for
  2^H ≤ j < 2^(H+1). Each derived quarter and half key has that same
  owner and slot number below 128 within its owner. Use the clear
  on that interval. A miss installs the links and live flag. A hit
  reads the certified links. Keep links of already live cells,
  including when both sides reference the same quarter. This proof
  needs neither a successful menu label nor distinct tip values.
* Each internal production issues one pair hash. The packet setup
  and answer have no other ECALL. See `OwnerMatched2752.lean`,
  `fixed`, for the 13-step preparation and the one-block equality
  at the actual query. Transfer the pair windows onto the capped
  image only up to the append dispatch. Its changes concern the
  ordinary insertion and miss path. The indexed append tests and
  writes memory without issuing. Charge the pending pair hash to
  the next unoccupied internal slot even when the append fails.
  Each successful insertion advances END. A failed one ends the
  run. Thus there are at most F − L internal productions.
* A tip has no pair hash after the menu. In
  `SignLogCapMenuRoot2752.lean` the root uses 23 preparation words,
  the request at 0x6fbc, and 26 answer words. This one request is
  the final block in 49. `OwnerTipScan2752.lean` uses ordinary
  instructions to probe older records and set flags. Every menu
  invocation belongs to its own tip slot, so at most L are issued.
* Issue the callback block only on the positive-debit path. Neither
  the full branch, directory overflow, twin, nor empty debit
  adds a call. Summing the three disjoint kinds of ECALL gives
  F + 48L + M ≤ 63620 + 48 × 13504 + 1150000 = 1861812.
  Weaken once to the walk interface. The 77124 extra blocks
  remain available inside that interface.

For the linear ordinary work let N count productions including such a
pending attempt. There are at most F. In every finite prefix, the only
requests without a completed production are on one active descent,
at most H. Charge a request from its entry until return, excluding
its recursive subcalls. It has at most one initial scan of a suspended
suffix and one more scan per returned child. Hence there are at most
F + H requests and 2F + H scan segments. This count includes a
last unfinished segment.

Use the instruction windows of [ChildInsert](SignLogCapChildInsert2752.md)
and [the lower meter](LogCapLowerMeter2752.md) with the owner PCs
and control base. The following allowances exclude the variable loops
already counted.

* Allow 100 per request for the fresh descent, seek or terminal
  full test. Root descent takes 13 and nonroot descent through the
  supplier setup at most 18. The full arm is the four tests and
  jump to miss. The caller resumes at the saved parent only on an
  actual return.
* Allow 100 per scan for entry, range setup, tag dispatch, and the
  exit on exhaustion or match. The nonroot seek through advance
  has fewer than 60 words and the dispatch area fewer than 40.
  Only the partner loop repeats in this interval. Charge four per
  tested record, placing the final match branch and orientation in
  the fixed part. The nonroot helper uses the ordinary tag path.
* Allow 200 per production for match construction and save or the
  post-menu scan and save. Use the production windows of section 3
  of [the cycle account](Uniform2754WorkerThreeLogCap2752.md).
  The tip tail through END is at most 7n + 9 including the early
  equal case by `OwnerTip.cost_bound`. In the internal case count
  the hash setup, reduction, stores and ordinary return once. The
  deep append helper returns to the old loop when PARENT differs
  from x6. Its early equal arm does the two flag stores and exits
  that loop. The indexed helper's eleven fixed instructions are
  allowed separately.
* Add 11 + 56 per indexed attempt for the fixed append and first
  root test. The resume reads the sibling and STEP, then the label
  chooses the helper at 0x3c18. A zero pointer advances STEP, a
  nonzero pointer saves the link cursor and reaches orientation.
  Both cases fit the first-pass bound 56 of the cycle account.
  Add 256 for the terminal miss, empty debit test, and entry or
  final partially traversed fixed windows.

The sum 100(F+H) + 100(2F+H) + 200F + 67I + 256 is below 764F
for each height. A partial construction already past the match but
before END can reserve its next unused slot at the match. If one
counts only returned slots instead, the active production needs
an extra reservation. The formulas here use the former convention.

### Offers and termination

At a root pair retain the two occupied addresses in x17 and x18.
On zero debit the two entry instructions and three-word miss return
zero without issuing. For a positive debit record the subtraction
and store before the call. The entry uses 22 instructions followed
by 17 for the packet. The packet consumes one block. After the reply
use `Capped.after_hash` in `SignLogOwnerBody2752.lean` with the split
table from the carried counts. Its ordinary bounds are 73 on no draw
and 12200 otherwise. Use the concrete Steps underlying the prefix
lemmas in `SignLogOwnerLocal2752.lean`. There are four cases.

1. Status zero and a remaining debit restore the ports and root
   cursor, returning to seek in 25 ordinary instructions. Charge
   the next root orientation or empty advance to this offer.
2. Status zero on the last debit returns zero. A failed screen on
   the fourteenth draw gives status four at the judge. The patched
   branch after 13 reload instructions then takes one branch and
   the three-word zero return. The external status is zero.
3. Status one with the twin veto returns zero. The veto is terminal.
   There is no obligation to construct a selected opening here.
4. Status one without veto returns one. Follow the chosen child links
   from the root pair by the row remainders. Each chosen pointer
   lies in an occupied prefix above the save area. At each depth
   the actual two child links give the next pair. This constructs
   `OwnerFinish.Route` by descending H−1 times, retaining the sibling
   at each step. The two selector bits follow by `Header.of_seek` from the physical
   selector words, and the menu links give `OwnerFinish.Records`.
   Apply `OwnerFinish.returned` and `OwnerFinish.ready` to the
   callback result. Together with k + H = 36 this gives
   `SelectedReturn`. The packer may still reject.

All return arms fit 25 ordinary after the judge. A no-draw offer
with a subsequent orientation takes at most 39 + 73 + 25 + 56 = 193.
On a draw replace 73 by 12200 and spend one extra 65536 allowance.
PAD starts at zero. Every continuing draw failed the screen and
increments PAD to a value below 14. A terminal draw may spend the
last allowance once. Therefore at most 14 are spent. Every issuing
edge consumes a fresh debit, even on a veto, and the miss branch
never replenishes it. Retry exits carry the caller PC, stack and
saved state above and discharge `OwnerStart.Returned` via status zero.

All local intervals either have a fixed length or a bounded loop
with a decreasing number of outstanding visits. For a global argument
apply the slot, scan, and debit counts to every finite prefix.
An infinite execution would require unboundedly many instructions,
whereas the same bounds apply to each prefix, including its incomplete
path. Equivalently induct on the remaining total instruction allowance
using the cumulative charges at the next cut. Each nonterminal cut
consumes a positive number of instructions. Compose the corresponding
fixed segments to obtain the two independent bounds at the first exit.

## Lean plan and remaining work

Use the actual Ring and decode witnesses in addition to Start.
Implement the proof with separate local rules for full, tip,
partner hit and exhaustion, deep save, both indexed outcomes, root
cursor, callback and miss. Carry the cumulative counts in the rules
and project to `FixedSegment` only after summing them. Each HASH
rule must bind its reply to the fixed hash. For the recursive
termination proof it suffices to track remaining instruction fuel
by subtracting the length already used from the sum of the block
and ordinary bounds. Keep the sharper block and ordinary inequalities
separately. The success-list proof can supply frame initialization
and local store lemmas. Its hypotheses on good lists, bucket size,
absent twins and successful emission cannot be used to discharge an
arbitrary search. The unconditional Lean walk remains to be proved.
