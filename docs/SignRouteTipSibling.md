# From the first lower-tree insertion to the second tip

[SignRouteTipSibling](../src/SignRouteTipSibling.lean) continues from the
[first insertion](SignRouteTip.md) at seek instruction 18. The results
are in `Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip`.

| Execution segment | Instructions | Cycles | HASH blocks |
| --- | ---: | ---: | ---: |
| Reload parent and finish the empty partner range | 21 | 21 | 0 |
| Test the parent and descend right | 18 | 18 | 0 |
| Test the new child and enter the tip handler | 6 | 6 | 0 |
| Total | 45 | 45 | 0 |

`Saved.draw` reads the parent pointer and STEP from the original frame
installation. STEP zero makes the partner range empty. The common
[return path](TopSeekZero.md) leaves STEP one and CUR zero. The parent
still has room, so the next draw selects the adjacent child.
`Saved.next` follows both seek tests using the installed END, LIMIT
and LEFT fields. Only the parent's STEP and CUR doubleword changes
between the insertion exit and the second tip.

| Layer | Parent | Next child | Header | Next PC |
| --- | ---: | ---: | --- | --- |
| HT0 | 256 | 513 | `0x10100` | `0x3a58` |
| HT1 | 512 | 1025 | `0x11100` | `0x452c` |
| HT2 | 256 | 513 | `0x12100` | `0x5030` |

The next child has no entries. Its triple starts at `0x80048`.
`second_tip` proves the run from the initial seek with one HASH block
at HT0 or two at HT1 and HT2. `piece_second` accepts the search
continuation at this new entry with the same remaining allowance.

## Running the sibling tip

[Draw.issue and Draw.run](../src/SignRouteTipDraw.lean) apply to
any `TopHash.TipReady` frame at a lower tip PC. All three sites
share the first 30 instructions and the ECALL with HT3. These
instructions use the live list length `(END - START) / 32` as
the nonce and read the tree index at `0x2008`. The return frame
protects that index and memory outside `[0x2000, 0x2060)`.

[Second.words](../src/SignRouteTipNext.lean) gives the eight
packet words on the first draw from the adjacent child. Its
nonce is zero. The three high limbs of leaf one enter the header
at bits 40, 41 and 42. The other six limbs occupy words 2 to 7.
`Second.reduce` runs this query, the extra query on HT1 and HT2
and the [reply reduction](SignRouteTip.md). The parent still has
STEP one and CUR zero. `two_tips` counts both tips from the initial
seek to the second list load.

| Layer | Second list load | HASH blocks from initial seek | Block bound from tree request |
| --- | --- | ---: | ---: |
| HT0 | `0x3b44` | 2 | 570,413 |
| HT1 | `0x4658` | 4 | 917,687 |
| HT2 | `0x515c` | 4 | 570,415 |

[loaded_tips](../src/LowerLeafSibling.lean) starts at a lower
tree request with its count table. It includes the prologue,
[leaf builder](LowerLeafGroups.md), frame installation and both
tips. `TwoTips.endpoint` identifies the second ECALL input and
reduced answer with leaf one's pre-export state and the original
x11 tree index. The list offsets put the first record below the
mark buffers. `TwoTips.read` retains all leaf triples and the
selected mark buffer. `TwoTips.record`, `transfer` and `slots_eq`
preserve the first inserted record, caller words and offer count.

[AfterTwo](../src/SignRouteTipPair.lean) places the initial search
continuation at the second list load. `piece_two` charges both
tips and leaves the resumed search invariant unchanged.
`VisitData.Searches.of_two` connects this continuation to the
[loaded visit](../src/SignLoadedVisits.lean) interface. The second
tips add five blocks across the three layers, so `two_tip_price`
gives 5,375,275 plus the three remaining search allowances. The
continuation must still cover the second insertion, subsequent
draws and resumes after declined offers.

## Cost from a lower request through the first matched pair

[`loaded_pair_exact`](../src/SignRoutePairCost.lean) starts at the
request with its count table. It stops at the matched branch before
the parent HASH. The [exact trace](../src/LowerLeafExactRing.lean)
supplies the instruction, cycle and HASH counts for this path.
`Exact.runs` gives the charged interpreter equality for any remaining
fuel, and `Exact.ring` recovers the block trace.

| Layer | Prologue, leaves and frame setup cycles at most | Descent, two tips and insertions cycles at most | Total cycles at most | Exact HASH blocks |
| --- | ---: | ---: | ---: | ---: |
| HT0 | 124,930,468 | 648 | 124,931,116 | 570,413 |
| HT1 | 211,254,407 | 956 | 211,255,363 | 917,687 |
| HT2 | 124,930,511 | 938 | 124,931,449 | 570,415 |

The setup column includes the four entry instructions, the
[leaf builder](../src/LowerLeafBridge.lean) and up to
`36 + 74 × length` cycles for frame setup. At HT2 the left descent
costs 150 cycles. Each tip costs 321 cycles including both HASH calls
and reply reduction. The first insertion costs at most 38 cycles,
the transition to the sibling costs 45 and its insertion and return
to the matched branch cost at most 63 together.

The caller still accounts for the salt and the HT3 opening. Later
search, parent work and retries are outside this prefix.

## The second insertion and the first parent pair

[TwoTips.insert](../src/SignRouteTipInsert.lean) uses the sibling's
installed frame to recover its empty list and its parent's modulus
of one. Both siblings use [Vacant.store](../src/SignRouteTipSlot.lean)
and [Vacant.save](../src/SignRouteTipSaved.lean). The signer stores
the two reply limbs, clears the links and flags, advances END by
32 bytes and returns to seek instruction 18. The first record survives
because the second list begins beyond the full first record.

[Shared.one_draw](../src/TopSeekOne.lean) resumes at STEP one.
The right child contributes one record and the left child supplies
the only partner. The labels agree because both are zero. The signer
puts the left and right record pointers in x17 and x18, leaves STEP
at one and sets CUR to the left record address plus 32.

| Segment | Instructions | Cycles | HASH blocks |
| --- | ---: | ---: | ---: |
| Store sibling, scan empty list and update END | ≤ 23 | ≤ 38 | 0 |
| Resume parent, compare labels and select pair | 25 | 25 | 0 |
| From reduced sibling reply to matched branch | ≤ 48 | ≤ 63 | 0 |

[TwoTips.pair](../src/SignRouteTipMatched.lean) combines these steps.
At the branch, `PairEntry.records` gives both 32-byte records.
`PairEntry.ready` supplies the HASH ports and child spans.
`PairEntry.table` recovers the empty parent list and the modulus
of the next higher frame for [the matched routine](../src/OwnerMatched2752.lean).

| Layer | Matched PC | Parent frame index | Next higher modulus |
| --- | --- | ---: | ---: |
| HT0 | `0x3ae0` | 256 | 16 |
| HT1 | `0x45f4` | 512 | 1 |
| HT2 | `0x50f8` | 256 | 8 |

[loaded_pair](../src/SignRouteTipAtPair.lean) reaches this branch
from the lower request and its count table with the same HASH bounds
as `loaded_tips`. The offer counter and tree index are unchanged.
`PairEntry.read` retains every exported triple and the selected
mark buffer. `piece_pair` and `VisitData.Searches.of_pair` accept
the initial continuation at this branch. It still covers the first
parent HASH, later draws and resumes after a declined offer.

## First parent insertion and return to seek

[PairEntry.words](../src/SignRouteTipParentHash.lean) identifies the
live HASH input. The header comes from the installed parent frame,
the tree index from the original request's x11, and words 2 to 5
from the two stored replies in left-to-right order. The last two
words are zero. The first insertion sees an empty parent list, so
the twin scan tests END exactly once. The ordinary return branch
follows because x7 is zero.

| Segment | Instructions | Cycles | HASH blocks |
| --- | ---: | ---: | ---: |
| Prepare the packet | 13 | 13 | 0 |
| Execute HASH | 1 | 130 | 1 |
| Reduce the reply and store the record | 29 | 47 | 0 |
| Test END, advance it and dispatch | 4 | 4 | 0 |
| Return to the grandparent at STEP zero | 21 | 21 | 0 |
| From the matched branch to seek | 68 | 215 | 1 |

[PairEntry.returned](../src/SignRouteTipParentDraw.lean) gives the
exact trace. The grandparent now has STEP one and CUR zero. The
[parent record](../src/SignRouteTipParentState.lean) holds the two
reply limbs, both child addresses, the label modulo the grandparent's
modulus and a clear twin flag. The parent has one record, STEP one
and CUR just past the left record. [Returned.children and Returned.heap](../src/SignRouteTipParentFrame.lean)
preserve both child records and identify every changed frame word.
The HASH packet and reply, tree index, offer count, original leaf
triples and selected mark buffer remain available at seek.

| Layer | Parent header | Grandparent | Seek PC | Blocks from initial seek | Block bound from tree request |
| --- | --- | ---: | --- | ---: | ---: |
| HT0 | `0x200` | 128 | `0x3954` | 3 | 570,414 |
| HT1 | `0x1200` | 256 | `0x4428` | 5 | 917,688 |
| HT2 | `0x2200` | 128 | `0x4f2c` | 5 | 570,416 |

[loaded_parent](../src/SignRouteTipParent.lean) reaches this state
from a lower request and its count table. `piece_parent` and
`VisitData.Searches.of_parent` charge one extra block on each
initial search. `VisitData.parent_price` gives 5,375,278 plus the
three remaining search allowances. The continuation still covers
the next descent, later draws and resumes after declined offers.

## Read-only descent to a new tip

[Descent.run](../src/SignLowerDescent.lean) checks a path through any
number of lower frames on the live signer image. Each frame must be
nonroot, aligned, in range and have END below LIMIT. In lazy mode with
CUR zero, each internal frame selects its left or right child from the
low bit of STEP. LEFT zero identifies the final tip. A path with `d`
draws takes exactly `18*d + 6` instructions and cycles. It preserves
memory and all registers outside `TopSeek.scratch`, so every frame
test can use the memory at entry. The earlier one-draw path to the
second tip now uses the same result.

[leaf_index](../src/SignLowerTipIndex.lean) identifies the exported
leaf at every installed tip. HT0 and HT2 map frames 512 through 1023
to leaves 0 through 511. HT1 maps frames 1024 through 1983 to leaves
0 through 959 and frames 992 through 1023 to leaves 960 through 991.
[Descent.fresh](../src/SignLowerFreshTip.lean) uses the original
START/END, header and triple pointer words and the live HASH ports to
prove `FreshTip`. This gives the installed header, a zero nonce, the
triple address `0x80000 + 72*i` for the exported leaf `i` and
`TopHash.TipReady` at the tip handler.

[Returned.third](../src/SignRouteTipDescent.lean) applies both
results after the first parent insertion. STEP one at the grandparent
takes the right edge. STEP zero at that child takes the left edge.
The two draws and final tip test take 42 instructions and cycles,
with zero HASH blocks. The triple for leaf two starts at `0x80090`.

| Layer | Grandparent | Right child | Tip frame | Installed header | Tip PC |
| --- | ---: | ---: | ---: | --- | --- |
| HT0 | 128 | 257 | 514 | `0x20100` | `0x3a58` |
| HT1 | 256 | 513 | 1026 | `0x21100` | `0x452c` |
| HT2 | 128 | 257 | 514 | `0x22100` | `0x5030` |

[loaded_third](../src/SignRouteTipThird.lean) reaches this handler
from the lower request and count table and retains leaf two's
readback. `include_descent` moves an initial search across any such
read-only path. `VisitData.Searches.of_third` leaves the price from
`parent_price` unchanged. The continuation still covers the third
tip's HASH, later draws and resumes after declined offers.

## HASH and reduction at a fresh tip

[Fresh.run](../src/SignRouteTipFresh.lean) applies `Draw.run` at any
`FreshTip`. Given the tree index and the nine live triple words,
`Fresh.Reduced.observe` identifies both the input and the reduced
value. The first ECALL follows 30 instructions. Its header combines
the layer and leaf tag with limbs 2, 5 and 8 shifted by 40, 41 and
42 bits. Word 1 carries the tree index. The six payload words are
limbs 0, 1, 3, 4, 6 and 7. HT0 reduces this reply directly. On HT1
and HT2, another 15 instructions prepare the second ECALL from the
first reply, the modified header and the same index.

[Fresh.loaded](../src/LowerLeafFresh.lean) connects this calculation
to the leaf builder. `Fresh.Endpoint` keeps a single pre-export
state for the live packet, both reply limbs used at insertion and
the nine words still readable at that point. The selected leaf's
mark buffer also survives. [Fresh.first_result and Fresh.second_result_export](../src/SignRouteTipFreshExports.lean)
recover the previous two answers at leaf indices zero and one.

[loaded_three](../src/SignRouteTipThree.lean) starts at the lower
request and its count table. After the read-only descent, it applies
the fresh-tip result to leaf two. Its list is empty, its parent has
modulus one and that parent's STEP and CUR are zero. The tree index
and offer count remain live.

| Layer | Blocks for leaf two | Blocks from initial seek | Block bound from tree request |
| --- | ---: | ---: | ---: |
| HT0 | 1 | 4 | 570,415 |
| HT1 | 2 | 7 | 917,690 |
| HT2 | 2 | 7 | 570,418 |

[include_fresh](../src/SignRouteTipAfterFresh.lean) charges a
fresh draw once on the initial search. `VisitData.Searches.of_three`
moves the continuation to the third insertion and retains the
previous resume invariant. `three_tip_price` gives 5,375,283 plus
the remaining search allowances. These still cover that insertion,
later draws and resumes after declined offers.

## From the third insertion to the fourth reply

[SignLowerListBound](../src/SignLowerListBound.lean) checks where
each complete list arena ends. All three end below `0x800000`, so an
insertion into any empty nonroot list leaves the mark buffers intact.

| Layer | End of arena | Parent of tips 3 and 4 | Fourth frame |
| --- | --- | ---: | ---: |
| HT0 | `0x74d0f0` | 257 | 515 |
| HT1 | `0x7b8880` | 513 | 1027 |
| HT2 | `0x7b0840` | 257 | 515 |

[Siblings.cross](../src/SignRouteTipCross.lean) starts with a
vacant left tip at frame `2*j`, its parent link and STEP zero at
frame `j`. It stores the reduced reply, advances the list end and
executes the parent return. [Crossed.next](../src/SignRouteTipRight.lean)
uses the root register, the original installation and five
surviving words in each of frames `j` and `2*j+1`. The parent has
STEP one and CUR zero, so the next descent goes right.

| Segment | Instructions | Cycles | HASH blocks |
| --- | ---: | ---: | ---: |
| First insertion in the left frame | ≤ 23 | ≤ 38 | 0 |
| STEP-zero return | 21 | 21 | 0 |
| Descend right and test the tip | 24 | 24 | 0 |
| Total up to the right tip handler | ≤ 68 | ≤ 83 | 0 |

[Siblings.run](../src/SignRouteTipRightDraw.lean) includes the
fresh right draw and reduction. `RightDraw.pending` recovers the
left record, its starting address and the parent's STEP and CUR.
[RightDraw.vacant](../src/SignRouteTipRightVacant.lean) proves the
right insertion conditions. Every parent of two lower tips has
modulus one, so their first labels are both zero.

[loaded_four](../src/SignRouteTipFour.lean) applies this transition
to the second pair. The fourth reply uses the pre-export endpoints
of leaf three. The tree index, offer count, all leaf triples and
the selected mark buffer remain available.

| Layer | Fourth draw | Blocks from initial seek | Block bound from tree request |
| --- | ---: | ---: | ---: |
| HT0 | 1 | 5 | 570,416 |
| HT1 | 2 | 9 | 917,692 |
| HT2 | 2 | 9 | 570,420 |

[piece_four and VisitData.Searches.of_four](../src/SignRouteTipAfterFour.lean)
charge the four tips and one completed parent on the initial
search. `four_tip_price` gives 5,375,288 plus the remaining search
allowances. The continuation still handles the fourth insertion,
the second parent match, later draws and resumes after declined offers.
