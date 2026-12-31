# A cache budget independent of menu width

Section 7.8.7.2.1 of the signer census needs a hard owner price on an
arbitrary exposed history. One can ignore the number of menu keys
actually selected at each height. Charge the **entire physical cache**
once in each owner visit. This leaves at least 10680 blocks of room.
This is a bound on the hard price used for exceptions. The ordinary
fresh success estimate still needs the distribution of the work.

The argument uses the owner walk decomposition of LogCapOwnerMeter2752
on `bramcohen/w12-cap-walk` at `df3dfa691`. All file names below refer
to src on that snapshot. The notation with suffix 2752 is omitted
after the first mention of each family.

## What the cache must preserve

A CacheSlot in SignLogCapChildCache2752 is an aligned base p with
0x80000 ≤ p and p + 64 ≤ 0x100000. Thus the integer

    (p − 0x80000) / 64

is in [0,8192), and it determines p. Write H(s) for the set of
these indices with nonzero word at p+56 in state s. The membership
test makes no reference to the two triples in the payload. In
particular a hash returning zero does not turn a hit into a miss.

For a complete local transition from s to t write b for the actual
number of chain blocks, excluding the tip root. The useful inequality
is

    b + 8 card H(s) ≤ 8 card H(t).

Apply it only between the initialization of the menu and departure
from the current visit. Retained s t implies H(s) ⊆ H(t) by choosing
offset 56. Silent s t implies equality of all the flags. Both compose
by SignLogCapMenuSilent2752. A chain begun with a cold destination p
ends with that destination hot. The next paragraphs justify the three
types of local transition. Their sum telescopes even when two keys
use the same address. Neither injectivity of a key encoder nor a
specific initial value of card H is necessary for this charge.

### Quarter and half fills

Use the actual branches of SignLogCapWalkResolve2752.resolvePrice
and SignLogCapWalkAdvance2752.advancePrice *before* their weakening
to the upper segment price. The hot quarter arm is the probe with
unchanged memory. The hot half arm uses a reflexive leg after the
side walk. Neither executes a chain. The register and link preparations
are silent on flags, including the link write to a cold record.

In the cold quarter arm, quarter_slot gives alignment and range.
The destination is cold when MenuChain.prefixRun starts.
MenuChainSpec2752.Done.flag writes 131, independently of Done.root
and Done.mark. The theorem retained_cold preserves all previously
live slots. At most eight blocks are used by this fill. Hence card H
increases by at least one and the inequality holds.

A cold half is a composite transition. In SignLogCapWalkFill2752.fillPrice
the two quarterPrice calls run sequentially. The half's flag remains
unchanged through these calls by the flag equality in resolvePrice.
Apply the quarter argument to each call at its own input state.
Then SignLogCapWalkHalf2752.halfPrice has a cold destination given
by half_slot. It gives a further eight-block bound, writes 131 at
the flag and preserves earlier hot records. Adding the three local
inequalities covers the half. This also covers a second probe of an
already filled quarter. Giving every half a fresh 24 blocks while
separately counting its quarters would overcount.

Use SignLogCapWalkMenu2752.runPrice and SignLogCapWalkTip2752.menuPrice
only for the sequence of pieces, side conditions and preserved state.
Their single 49-block allowance discards which branches were hot.
Charge the one-block root separately to its destination tip slot.

### Between calls

Here are the frame checks in the walk decomposition.

* A kept control step leaves memory unchanged. A cursor update only
  changes the frame word at offset 24. Store.cursor in
  SignLogCapWalkMove2752 produces a fixed frame. Its framePool
  projection and SignLogCapChildAfter2752.frameSilent protect the
  whole interval above.
* PairMemory.silent in SignLogCapChildMemory2752 covers pair production.
  Deep saves write the child slot and the frame. In Store.deep
  (SignLogCapWalkDeepSave2752) the updated slot and any older twin
  are in the child pool starting at or above 0x104000. The relevant
  frame addresses start at 0x101040. Neither interval meets a cache
  word. An indexed publish writes a head or a link at offset 28
  in the same pool, or returns a miss with unchanged memory.
* For a callback, SignOwnerOfferCall.Outside contains every word below
  0x100010. The additional exceptions in SignHT0Callback.Away are
  0x18f8 and the intervals [0x4000,0x4060) and [0x42000,0x420a8).
  The additional excluded address 0x2008 in the return frame is also
  below the cache. Therefore the frame used by SignLogCapWalkPay2752
  at ok.frame preserves every flag. The special status-four outcome
  in SignLogCapWalkOffer2752 has the same exclusion. If selection or
  rejection ends the search, no further fill can occur on that visit.

Consequently all transitions between chain fills are nondecreasing
on H. For a truncated run one can count the last incomplete fill
against its still cold slot. Alternatively complete just that chain
with the fixed hash to apply the same inequality and discard later
blocks. Either method gives at most 8 × 8192 = 65536 chain blocks.
A later retry is a new visit with a new budget.

## Destination slots

For every frame j retain the occupied count c(j) at each walk cut.
Use the store invariant and the paid tree's first-full exit. At a
nonroot dispatch Store.dispatch (SignLogCapWalkFull2752) either
takes the Miss path with no production, or gives c(j) strictly
below capacity. Label a production by (j,c(j)) at the moment the
tip or pair hash is requested. A parent that descends for a new
child has no charged production yet. When the child returns, the
parent's count is unchanged.

* A tip uses Store.leaf in SignLogCapWalkLeafSave2752. It has exactly
  one tip root and an update to bump c j. The cost of the preceding
  fills has already been charged.
* A deeper internal match uses Store.deep. It hashes one oriented
  pair and saves one slot. The deeper veto is a flag on a saved
  slot. It does not rewind END.
* For either indexed child charge the pending pair before the
  append test. SignLogCapWalkPublish2752.publish either returns
  Inserted or goes to miss. In the former case the save advances
  the occupied count. In the latter there is no later production
  in this visit. A cutoff while producing a slot is handled by
  the same terminal case.

All other changes preserve the counts or return from the tree.
A suspended cursor resumes the search for a new pair, without
rehashing a saved pair. Thus at the next production of the same
frame the ordinal is strictly larger. Distinct frames give distinct
labels. This injects charged productions into the capacity sum of
SignLogCapChildReserve2752. The root callback is outside this sum.
It takes one block only at positive debit and decreases that debit
before the next callback. Neither the empty-debit return nor a
directory miss introduces a root hash.

## Directory entry after a retry

Rebuild the two head arrays at each installation. Use the two
cleared, aligned 512-byte intervals of Uniform2754WorkerThreeLogCap2752
§2 on main `9b5586cc3`. A bucket head for residue k is base + 4k
with k below 128, hence valid and distinct from all other heads.
The empty chain and zero terminal link follow from the clear.
Between indexed productions the only permitted modifications to
these chains are the tail-link updates. The current child is 2 or 3,
so its parent is the root. The frame is a valid 64-byte span and
the root comparison takes the indexed arm. The caller sets mode
zero on the paid first list. These are exactly the local premises
of publish. For the owner, Heads.clear in SignLogCapWalkBank2752
initializes the two directories, Heads.move transports unaffected
links, and Heads.peer preserves the other bank. The fresh slot is
outside both occupied prefixes, hence its own link is distinct from
all current ends. A successful publication returns the bound on
the appended length. Heads.publish therefore restores the chain
invariant. A rejected publication needs no successor invariant.

This induction is within one run and can be restarted after each
clear. For an upper replay use the corresponding upper-tree layout
and the same empty-head argument. No relation between the two
pre-clear heaps is required. Concluding that *which* branch was
taken agrees between two upper visits still needs the common
address and carry argument of SignRowsReplay2752. The hard
price itself applies separately to each visit.

## Totals and scope

| Width | Fixed | First-list slots | Cache | Offers | Extra | Total | Hard allowance | Slack |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 780143 | 54916 | 65536 | 1150000 | 97 | 2050692 | 2061372 | 10680 |
| 32 | 793974 | 56420 | 65536 | 1150000 | 97 | 2066027 | 2078683 | 12656 |
| 64 | 807293 | 63620 | 65536 | 1150000 | 97 | 2086546 | 2102862 | 16316 |

The arithmetic is in scripts/SignerPriceCheck2752.py. The hard
allowances are the three strict width exponents plus 1250000.
The proof is pointwise on the paid paths of the owner walk, so
it survives conditioning on any history with those paths. It
depends on the local entry and progress invariant in 7.7.3.3.2.
A standalone Lean proof of the full invariant still needs the
rules input of SignLogCapWalkEntry2752.walk_of_edges. The hard
price leaves the ordinary fresh success moment, distribution of
new probes and continuation law to be proved separately.

### The upper-tree directory on a replay

For the three HT searches, sometimes called lower searches in the
machine files because they are below the key tree, the relevant
invariant is the one at `df3dfa691` in SignLogCapLowerArena2752.
There is a direct way to discharge the per-call directory premise
without reconstructing a previous attempt's memory. The following
references use the SignLogCapLower prefix.

1. At every paid entry, LowerSupply.lower_after starts the installed
   search with Boot.first_entry at the actual First state. In first_core,
   First.heap supplies Indexed. Arena.empty supplies both Resident
   witnesses at Account.empty. No assumption on an older arena occurs.
2. In the continuing case use the same induction on remaining as
   Finish.finish_point. Keep Core and Point, hence the current Arena
   at every interior boundary. Arena.root preserves it across a root
   transition. Arena.resume uses Resident.resume across a continuing
   callback. Arena.changed and the deep-save case preserve the banks
   during changes below the indexed children. These operations concern
   the same visit. A later paid attempt uses step 1 again.
3. At a save, Commit.SaveSite.save splits by the frame number. A frame
   below the two indexed children takes the deep branch. On a root child
   the frame number is 2 or 3 and its parent index is 1. The site
   supplies free capacity, table, bound on the modulus, slot, pointer,
   mode and front limit. The saved child witnesses give Both. Apply
   IndexReturn.Arena.index_return and Indexed.Arena.indexed_save.
   At the latter step Arena.hash preserves the banks and Arena.stage
   accounts for the pending write. The label and bucket equations fix
   a Fin 128 index and the head position in that bank. The frame span
   supplies both 4-byte accesses. The new record has a null next link.
4. Stage.Staged.append takes the two Resident witnesses at j and 5−j.
   They are distinct. Append.Resident.append_finish and
   Calls.Resident.appendCall supply the 256-count Outcome. In the miss
   case the heap is unchanged and the search leaves. On success the
   chosen tail changes once and the other bank is preserved. The
   resulting Arena at the bumped account is exactly the induction
   premise for the next boundary.

Thus the indexed argument is local to each call, covering the same
HT layer reached twice as well as two distinct layers. The comparison
of their success flags still uses the address relations. This is an
inspection of written Lean at the cited branch. The top-level CountedSupply
conclusion alone does not expose this internal invariant.
