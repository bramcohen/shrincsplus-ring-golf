# Lower search charges at 2,752

## Approach and estimate

Use sibling pairs for the paid lower trees. The installed
schedule has equal capacities at both children even at the
HT1 modulus change. For the parents from 1 through count/2−1,
write d for the size of either child, C for the sum of 2d
and P for the sum of d². Directly summing the constant intervals
in LogHeap.schedule gives the following totals.

| Layer | C | P | Root child |
|---|---:|---:|---:|
| HT0 | 98224 | 162441248 | 11800 |
| HT1 | 101520 | 108655362 | 9270 |
| HT2 | 101064 | 144058636 | 10988 |

## Proof

At each deeper pair bill 4 per partner inspected and seven
per earlier record visited during production on either side.
The even and odd draw lengths are k and k+1 at positions
2k and 2k+1. Their successive base indices k² and k²+k
end at d². Retaining the next index on resumption gives at
most d² total partner inspections. Inserting at current length i
accounts for at most i earlier visits. Twice the accumulated
visits through length n are at most n(n−1). For the two
children together this yields at most d(d−1). Thus 11d²
suffices including the case of a last unfinished scan.

In the root pair charge instead 10 per comparison and at most
256 comparisons per pending record, including a failing last
one. This contributes at most 5120d. Orientation is already
covered by the reserve of [OfferReserve](LogCapOfferReserve2752.md).
Allow 764 ordinary and two blocks per slot for all linear work,
including installation. The combined bound is exactly the
work and block allowance before the first offer in
SignLogOfferSupply2752. The row sums are independent of the hash.

## Lean cost

Prove the sum rule once for a constant interval and use each
interval once with an arbitrary weight. Check only the capacity
field on the bounded index types. Keep the budget combination
at symbolic layer and use the three sum identities at the end.

## Indexed insertion

For termination keep only a chain of record addresses per head,
distinct end slots, and a predicate on live records. This predicate
can record membership in the occupied part of the child. There is no
assumption on hash outputs or the distribution of bucket sizes.

Initially each cleared head is its own end and its chain is empty.
For a fresh slot assume that its link is zero and distinct from
every end. The bounded machine walk takes at most 2560 steps
including an unsuccessful comparison. On failure it jumps to miss
with memory unchanged. On success extend the chosen chain by the
fresh record and set its end to the fresh link. The write is at a
previously zero pointer. On any other chain every nonterminal
pointer is nonzero and the end is distinct, so the write preserves
the chain. Enlarge the predicate to include the new record. The
new end is distinct from all other ends by freshness.

For a suspension it suffices to preserve pointer reads at the heads
and the links of live records. Induct on each chain to transport it,
including the zero at the final link. The same argument applies to
a suspended suffix. All proofs are symbolic in the address map
and use one application of the existing bounded walk per insertion.

## Resuming a root sweep

While the opposite child stays fixed, keep the suffix at the selected
slot and membership of each remaining address in that child. At the
first scan the saved cursor is zero, so the bucket determines this
suffix. On a hit the 13-step scan writes the address of the first
record's link to the cursor. That address fits in 32 bits and is
nonzero. The cursor store is disjoint from each live link, so the
tail at the new selected slot survives. A suspension need preserve
only that nonzero saved cursor and the live links, including the link
at which the suffix starts. For an empty suffix the same scan
advances with unchanged memory. This yields a strict descent on
suffix length without inspecting the hash. Use the machine scan and
tail lemmas once each, with symbolic link preservation.

The entry at 0x3c54 reads the parent and prepares the head slot
in seven further instructions on the indexed path. The entry lemma
already incorporates this charge. Apply the same insertion argument
at its loaded state, where the only register change is x9. The chain,
new record pointer and return register are unchanged. Thus the cost
from this PC through either return is at most 2567.

## Establishing both banks

The shared clear routine uses 390 ordinary steps for its two arrays.
At index i the shifted head address is in the doubleword cleared at
i/2, at offset zero or four. Validity of that doubleword implies
validity of the four-byte word and either extraction
gives zero. Equal shifted heads have equal offsets by cancellation
modulo 2^64, since each offset is below 512. This supplies the two
empty banks directly from the layout contract even when nothing
is known about the previous contents. Prove these relations for a
symbolic bounded index, using no case table of individual heads.

The initialized heap already contains Cleared at both limits.
Extract these zero reads from Indexed and apply emptyBank directly,
without executing clear again. Head validity uses just alignment
and the upper bound on each of the two installed limits.

## Spatial separation

Write b(j) for the list base and d(j) for capacity. Consecutive
bases differ by 72d(j) without wraparound. By induction the bases
are monotone. Each occupied address b(j)+32i with i<n≤d(j) is
8-byte aligned, nonzero, and lies entirely in the first 32d(j)
bytes. The link at offset 28 and the record itself fit the
32-bit pointer representation. At either root child the capacity
exceeds 12, so the next 512 bytes lie in the same allocation.
Every head is at the limit plus 4k for k below 128. This separates
the heads from the first list of their own row. Monotonicity
separates that entire allocation from each other row. Prove
the row bounds symbolically from list_step and list_span, with
only six closed capacity tests at the root children. A live record
predicate uses an existential bounded list index. Inclusion
and freshness when incrementing the length follow from the
address formula without inspecting memory.

## Transport through a refusal

For each word at or above 0xc0000 its containing doubleword is
also above the callback spill, the changed bitmap and the packet.
The root cursor at 0x92040+28 is below the spill and above the
other changed ranges. Its aligned read is therefore preserved too.
The restored register snapshot includes x4 and x7, so at the root
the cursor expression still uses 0x92040 and the pass is still
zero. Consequently a held suffix and the two banks can be carried
through every Again. This requires no assumption on a decision or
a comparison. Use the frame field on the aligned word and the
snapshot equality on two projections, then apply the symbolic
transport lemmas.

## Inserting in one of two resident arrays

Keep the length bound of each chain by the length of its child
along with live membership. Empty chains satisfy it. Before insertion,
the pending record at index n has room by n < d and is absent
from the entire old live region. Its link is disjoint from every
head. Use Bank.enter. On success the chain at the chosen head
increases by one and all others keep their lengths, so all lengths
are bounded by n+1. On failure the previous banks survive unchanged.

The terminal slot written on success lies either at a shifted head
or at the link of a live record. In both cases its address and the
next three bytes lie in that child's allocation. The opposite
allocation is disjoint, hence each opposite head and live link is
a different valid four-byte address. The one-word store therefore
preserves all pointer reads in the opposite bank. This proof only
uses the bounds of the two allocations and is independent of the
contents of the chains. Use one invocation of the machine entry
lemma and establish the frame by pointer congruence.

## Sweep step on the installed rows

When x4 is the root, CUR is below all list allocations. A step
starting with either an initial or a resumed suffix leaves both
banks resident. In the hit case apply the disjoint store lemma to
the cursor and both banks. For exhaustion use memory equality.
The next suspended state has exactly one fewer partner. At the
first sweep step its length is at most the live count, since the
initial suffix comes from a bank with that length bound. The
following lemmas specialize the scan result using these bounds
and the link-fit proof for live records. They need only one case
split on scan exhaustion.

The preceding JAL only changes x1 and the PC. At the installed
calls this gives at most 2568 and 14 ordinary steps respectively.
The inserted branch returns to appendPC+48, the miss branch to
appendPC+628, the partner branch to scanPC+24 and exhaustion to
scanPC+52. In each case the low bit cleared by JALR was already
zero. Check these four equalities per layer as closed constants
and transport the resident memory invariant across the JAL.

## Reload from the root

At the seek PC with a nonzero saved cursor, the existing
reload_resumed_with_step lemma reaches word 38 after 19
instructions. This is the scan call in each layer. The current
supplier is at its first address plus 32 times the half-step
quotient. With the recorded start and an in-range quotient this
is a live record and its label load is valid. The peer limit
is only needed when the saved cursor is zero. Memory is unchanged,
and the restored x4 points back at the root, so a held suffix
stays held. Thus a resumed scan costs at most 19+14=33 before
orientation. The remaining 23 of the 56-cycle allowance can
cover the orientation. Use the three installed code slices
for each layer, then apply the reload and scan lemmas symbolically.

## Orientation

After a hit, the side test selects either three instructions
copying the supplier to x17 and subtracting 32 into x18 before
jumping, or the reversed placement and jump. The common root
branch reaches the offer PC. Each side therefore takes exactly
five ordinary instructions. Use the instruction proof from
SignLogCapRoute2752 with unit cycle checks for all five steps.
No memory changes and only x17 and x18 are written. A resumed
match uses at most 38 ordinary instructions including reload and
scan. A fresh match after returning from the child uses at most
34, since the fresh reload costs 15.

## Child trails

Only the selected route is required by LowerCall.Stop. At height
zero retain two valid cells. At height n+1 retain two valid cells
and require the child pair of the one selected by route bit n+1
to have the invariant at height n. That selected record must be
in a list above 0xc0000. Unselected children require no recursive
hypothesis. The shift in HT1 is handled by using Lower.bit at the
actual row and the actual depth throughout.

By induction unpack this invariant as a function on heights.
At a successor update only the new top pair. For indices through n
the old values are unchanged, including in all child equations
except the new top edge, which is exactly the defining child
read. This supplies both the child trail and the lower bounds
needed by the callback. A frame preserving the selected child
reads preserves the same invariant, by induction. In particular
the callback preserves all such reads because adding 16 to a
valid list cell neither wraps nor enters the spill range.

## Offer from a nonempty suffix

The root scan with a nonempty suffix must take the hit path.
Compose its 14-step bound with the exact five-step orientation.
At this cut both live records satisfy the entry bounds, and
only the cursor word at 0x92058 changed. Consequently every
linked path valid for the ordered pair before the scan remains
valid afterwards. This suffices for Stop; in fact the path is
needed only if the counter is positive and the veto is absent.
Both banks and the tail survive orientation because the memory
and root pointer stay fixed. The caller's link, control count,
safe memory and refusal pad are disjoint from that single write.
Keep the actual two steps proofs composable and handle the two
orientations by choosing the ordered pair once.

## Empty suffix

Exhaustion takes the advance branch at seek word 51 in at most
14 steps. The root controls and step register survive the scan
and its memory is unchanged. The four-step advance increments
the low counter and clears the high cursor at 0x92058.
Thus the two banks, caller, count and refusal pad survive, and
the root is fresh for the next half-step. The bound on the next
step follows from the root capacity. This costs at most 18
ordinary from the scan call, or 37 from the resume PC. Apply
advance_half_step and use a shared memory relation for states
differing only at 0x92058.

## Composing consecutive matches

Keep the two resident banks, root step, supplier base, and a
linked path for each partner remaining in the suffix. A hit
changes only the cursor. The supplier base is read at 0x92080
or 0x920c0 and is preserved by that store and the callback.
The step field, left link, mode and root registers survive the
callback by its frame and restored snapshot. All remaining
paths read only high record cells. On Again, drop the first
partner, transport the remaining paths and apply the reload.
Together with the previous case this gives the two alternatives
at a resumed seek, a fresh root in at most 37 instructions or
another offer in at most 38. Neither alternative increases the
remaining suffix length. Only the offer case can recur without
advancing the root, and that case consumes a partner.

## Fresh child return

At seek word 18 keep the supplier and peer banks, supplier
start, zero root cursor, return link and live supplier index.
The child must supply a stored label below 128 and the peer's
limit must be its head base. Apply child_return_fresh_scan.
The 15-step run preserves memory and gives x20 as the supplier
address. Its label and the peer limit therefore select exactly
the corresponding shifted head. The initial suffix is the full
chain at that head and has length at most the peer count.
A trail for every live peer suffices for the selected suffix.
This proof uses one closed bound on either peer frame and the
symbolic resident bank and memory lemmas. No distribution or
uniqueness of labels is required.

Also retain the registers outside the seek scratch set and x1
up to the offer. In particular this retains x27, the radix for
further hash calls. On refusal the restored snapshot supplies x27
and the remaining hash ports are set by the resume block. Without
a callback the same register preservation applies through advance.

## Charging deeper rows

Word 38 is a call on the installed image. On nonroot frames
the callee loads the tag and returns through x1. Count the
call and the three callee steps explicitly. In particular x1
is scratch here. From word 39 onward use the unchanged slices
of TopSeekPartner. For i unequal records followed by a match
the step count is 4i+9, including the matched record and the
five-step save and orientation. With n unequal records and no
match it is 4n+5, including the final advance. Both are exactly
four times the number of visited partners plus five. This
distinction matters when a row is suspended before its end.

Use the least matching index when one exists. The preceding
records differ, the hit is in range, and the saved cursor is
one record past the match. With no match the final cursor
equals the exclusive limit. Relocate the short symbolic
instruction proofs from TopSeekPartner on Window.segment,
checking only slices outside word 38. Preserve the cursor
and write invariants in the induction over unequal records.

With mode zero the range setup from word 24 takes nine steps
and uses the unclipped end. The helper contributes four.
Including the final five from the partner test gives exactly
18+4v where v is n on exhaustion and i+1 on a hit at index i.
The updated doubleword is at frame+24. Its low half increments
and its high half clears on exhaustion. On a hit the low half
stays fixed and the high half becomes the address just beyond
the visited partners. Carry the actual write and register facts
through the preliminary steps, allowing x1 for the new call.

## Connecting the cursor to the row budget

Let the supplier and peer rows have the common capacity D.
At step t below 2D the supplier index is t/2 and the peer
length is N = t/2+t%2. For a saved peer index r ≤ N the
incoming cursor names record r, including the exclusive end.
The two start reads and the step registers make current and
limit exactly the supplier record and the peer record N.
The half-step bound implies both shifts fit. The suffix span
has length 32(N−r) by record_num. A visit at offset v uses
record r+v. The hit cursor is therefore record r+v with
v positive, and exhaustion has r+v=N. The prior ordinal
start(t)+r plus v is at most start(t+1) and reaches it on
exhaustion. Apply the row theorem with these identities and
use the sibling product bound proved above.

## Dispatch on a nonroot frame

Use the installed seek test. A full list takes four steps to
the full branch and one unconditional jump to the parent miss.
The control register is preserved, so this is a Stop at which
Again is impossible. A nonfull leaf takes six steps to word 65.
A nonfull internal frame takes six steps to the join, then
nine more to word 24 with a saved cursor or twelve more to
the child seek without one. These read-only paths preserve
the exact frame, step and side expressions from the initial
state until the join selects the child. Use the window lemmas
and compare the three full and miss addresses as closed words.

## Hashing a leaf

Reuse the existing symbolic executions in SignRouteTipDraw,
SignRouteTipExtra and SignRouteTipReduce at the capped image.
The initial 30 ordinary instructions and one block are common.
In HT1 and HT2 the next 15 ordinary instructions prepare a
second block. Use the same fixed hash for both answers. The
tail and reduction use 13 instructions and 16 ordinary cycles
in every layer. Thus the fixed segments have one block and
46 ordinary for HT0, two blocks and 61 ordinary for HT1 and
HT2. Their postcondition is the original reduced state relation,
including nonce, preserved frame and tree word. Use local
CodeAt checks and the old call and reply facts, with the
instruction proof and argument validity established separately.

## Insertion in lazy mode

The installed word 42 calls the append helper. Separate words
0 through 41, 43 through 53 and 54 through 56. A nonroot pair
uses 13 ordinary instructions to prepare one block and 28 more
instructions costing 46 ordinary through the pending stores.
At depth two or more the call plus four helper instructions
replace the old single load of START. The twin scan takes at
most 7n + 2 for n earlier slots. With x7 zero the END update
and branch take three more cycles to seek word 18. This gives
69 + 7n ordinary cycles for the pair or 42 + 7n after leaf
reduction. At depth one the indexed append replaces the twin
scan and returns directly to the END store or misses.

The first 17 stores and arithmetic instructions have the same
memory result as the old 18-instruction fragment. Read back all
four doublewords before any helper access. They are the two
limbs, the two links and the label with zero high half. A
64-byte node separated from END is therefore unchanged at
offsets 0 and 16. This gives the helper's parent test and START
load. The resumed x16 is START, x8 is the old END, and
END − START = 32n supplies the twin loop layout. Keep x1 and
x9 outside the preservation claim since the append call writes
both. This works for a leaf or a pair without assumptions on
the returned limbs.

## Successful indexed append

At the tag return, word 54 of the matched block, the chain has
already been extended. Finish takes three ordinary cycles in
lazy mode. END changes the single doubleword at the child frame
below 0xc0000. Every bank head and live link reads an aligned
doubleword at or above 0xc0000, so both bank witnesses survive.
Together with the indexed append this costs at most 2571 after
the pending entry. The failure path never writes END.

## Table at a free nonroot frame

For a frame j with 2 ≤ j < count, its parent j/2 is below the
first tip. Each possible modulus there is positive and at most
512. For moduli at most 256 the remainder of 2^64 is less than
256, and for 512 it is zero. Thus the label arithmetic applies.
The frame at 0x92000 + 64j and its parent lie entirely below
0xc0000. Read START, END, PARENT and the parent modulus from
the live frame. If END addresses record n with n below capacity,
that slot has 32 aligned bytes and END = START + 32n without
wraparound. These facts give the table and both frame spans
used by the store, including when the frame is a tip.

At the first leaf, use the two installed Fields witnesses for
the cut and its parent. Both bounds of the empty list extend
back to the same address because the arena lies below 2^32.
The cut is a power of two at least 512, the parent is not the
root, its modulus is one, and the first triple begins at
0x80000. Thus the leaf theorem with n = 0 applies without an
additional readiness premise. Its scan cannot encounter a
twin, so the saturated 103 ordinary allowance suffices through
the return to seek.

On a successful deep partner scan, the chosen pointer lies in
the peer prefix of width floor(step/2) + step mod 2. Its other
input is record floor(step/2) in the draw row. The step bound
puts both within capacity, so either orientation gives two
aligned HASH sources. The scan writes only STEP/CUR at frame
offset 24. START and END at 0, PARENT at 16 and the parent
modulus at its offset 8 therefore survive. This last separation
uses frame stride 64 and needs no assumption about record
contents. The preserved HASH port registers and nonroot test
give readiness for the matched pair without assuming it at
the end of the scan.

After END the six unchanged instructions beginning at seek
word 18 return to the parent, select the sibling by toggling
address bit 6, reload STEP and its parity, and start at the
first sibling slot. Use the installed window and frame spans.
At the first leaf the sibling is cut + 1 and its list is
empty. The return reaches word 24 with STEP zero and a zero
width scan, so the advancing branch is forced.

The deep scan can mark the new entry and one old twin, both
inside [START,END+32). At any other address except the active
frame's END doubleword, use the scan relation and the pending
store frame in sequence. Include the HASH scratch range only
in the statement going all the way back before HASH. This
preserves both independent banks, the other frame words and
the mutable caller data. The low START half of the active
frame is unchanged, the high half advances exactly 32, and
x26 either stays unchanged or becomes one.

For the caller frame, every active frame j is at least 0x92000
and strictly below 0xb2000. The list region starts at 0xc0000
and ends before 0xff6000. None of these addresses overlap the
caller words, either counter, or the saved return. Compose this
with the single parent STEP update to retain Transfer and the
pad equality at the first return to parent seek. The prefix
budget is 103 + 6 + 18 = 127 ordinary and the original tip blocks.

## Accumulating charges during search

Record two counters per sibling pair for the number of produced
records on the left and right, including a pending last record.
For a deeper pair also keep the cumulative partner index from
the row lemma. Use the sum of the lengths for the linear part
of the cost. A new record of either side pays two blocks and
512 ordinary. The root pair also pays 2560 per record. Each
deeper pair pays seven times the sum of the two triangular
numbers and four times its cumulative partner index. A hit can
change both a producing pair and the scan in a different pair.
Add the charges in either order, with no machine step between
the two accounting changes.

The lengths are bounded by the equal sibling capacities and
the partner index by their square. Hence these accumulated
charges use at most two blocks per available slot and leave
252 ordinary per available slot out of the 764 linear allowance.
This split permits 160 per installed slot, with 92 more for
launch, frame changes and the last unfinished descent. The
512 covers the planned 64, 48, 64, 96 and 200 allowances with
40 to spare. The extra eight instructions of indexed append
and three of END fit in the save allowance. The root scan
orientation reserve remains separate.

At a deep row with live cursor index r and current supplier
step t, require swept to equal start(t)+r. If v partners are
inspected, the row lemma bounds the new index by start(t+1)
and the latter by the squared capacity. Update swept by v,
leaving the lengths untouched. A miss returns the next index
exactly at start(t+1). On a hit leave the index at start(t)+r+v
and use the new record charge of the parent frame. This charge
pays the matched pair through the actual save. A step
increment with v = 0 has no quadratic charge, so it uses the
linear allowance of the just completed supplier step.

Combine a successful scan with its nonroot pair call up to the
append site. For v inspected partners the ordinary charge so
far is 18 + 4v + 59. The reservation after the pending store
must cover 7n + 10 in a deep frame or 2571 in an immediate
child. In either case at least 400 ordinary cycles of the
linear record allowance remain after reserving the return,
as 77 + 11 + 400 ≤ 512. Count the record even on terminal
indexed failure. When the scan exhausts, pay the 18 from the
completed supplier step, no record is produced.

## Child links on the selected path

Let d be the route depth and r the route number after the HT1
adjustment. At remaining depth n the parent frame is

    J(n) = 2^(d−n) + floor(r / 2^(n+1)).

It starts at J(d) = 1 and J(n) is twice J(n+1) plus bit n+1
of r. At depth zero J(0) is below count/2. For HT0 and HT2
it is at most 511. At HT1 it is at most 991 for r below 960
on the long route, and at most 511 on the short route after
subtracting 480. Every parent encountered is therefore internal.
This check avoids a uniform depth assumption for HT1.

Require each live record in an internal frame to have live
children in its two child frames in left-right order. Starting
with a pair at frames 2 and 3, induct down the selected path.
The chosen record at each positive remaining depth is in the
next internal frame, so its two pointers give the next pair.
At zero only the two cells themselves need to be valid.

An empty collection satisfies the link condition vacuously.
A scan changes no lengths, and any operation preserving the
child words of occupied internal entries transports the condition.
For insertion, all old links point to records which remain live.
The new slot is the only additional case. On an internal save
require its two child words to name a pair in the pre-insertion
collection. On a tip save there is no additional obligation.
This argument allows earlier flags and bucket links to change.

Distinct live or pending records occupy disjoint 32-byte
intervals. In the same row subtract their indices and use
stride 32. In different rows the earlier interval ends before
the next row starts since the installed stride is 72 times
capacity. Consequently a +16 link word in a live record cannot
alias +24 in any record, including itself. The fresh slot is
not live before its store, so every earlier +16 word survives
the entire store. Read the new +16 word as the two zero-extended
child pointers, both fitting 32 bits by arena bounds.

After the pending store an indexed append can write a bucket
head or the final link at offset 28. Rounding a head address
down to a multiple of eight keeps it past every child field
in its row, and rounding the final link gives offset 24.
The separate END write is below the record arena. The callback
also preserves all memory from the base of the arena upwards.
Thus both updates preserve the extended forest.

For frame i and step d, the drawn row is 2i + d mod 2 and
its peer is 2i + 1 − (d mod 2). On return the drawn row
contains index floor(d/2). A successful scan over v positive
entries from cursor r uses partner index r+v−1 below the peer
length. Putting the draw first for even d and last for odd d
therefore supplies the two live pointers in order. At i=1
the same rule uses any live member of the peer bucket.

Keep both indexed banks alongside the forest with the same
length map. A cursor or step write below the arena leaves all
three unchanged. Recharging a scan likewise leaves lengths
unchanged. For a callback use its frame property directly on
each address from the arena base upwards.

Before appending, the 32-byte pending store preserves all
old bucket chains. Every head lies past the last possible
record in its own row. For another row use the disjoint row
intervals. Each live link lies in a record distinct from the
pending one, so its aligned read remains unchanged. The
deep scan case is simpler since both indexed rows lie
entirely before the start of every deep row.

Between the pending store and completion of append, use the
new length for the forest and the old lengths for both
banks. Successful append advances exactly one bank length.
Together with the unchanged peer bank this restores agreement
with the forest. A miss ends the call before agreement is needed.

For an indexed save the residue register is the low 120 bits
of the hash answer reduced modulo the parent modulus. The
root moduli are at most 128, so this gives a bucket index.
The two 32-bit writes at offsets 24 and 28 store that exact
index and a null link. The earlier 17-word prefix and the
18-word store used for direct scans agree on memory. The
extra word in the latter only reloads the start register.
The pending slot is above the frame, so the pointer at
frame offset 8 still supplies the base of the head array.

The fresh tag also survives completion of append. The old
end of its chain is either in the head area or belongs to
a strictly earlier record. Its aligned doubleword therefore
misses the fresh slot. The final END write is in the node
frame below the arena. Hence the tag read by the returning
parent agrees with the bucket chosen before append.

To compose the indexed case, first move the arena across the
hash frame. At row 2 or 3 the two loads of parent and limit
are valid at constant offsets. Use the root pointer for the
parent check and the label lemma for the initial chain. The
append bound remains 2571, including the final END update on
success. The miss and success cases retain their concrete
register and memory postconditions for the caller.

For either kind of save, restrict the frame claim to addresses
outside the arena and the hash scratch region. Except for
the frame word containing START and END, memory there stays
unchanged. A bucket write may target the head array beyond
the current END, which is why the deep-save frame claim does
not apply directly to this case. The append instruction
sequence preserves x4 and x8. Its final store replaces only
the upper half of the node word with the fresh slot plus 32,
which fits by the arena bound. A miss skips both stores.

The handoff uses only addresses in the low protected ranges,
the two control words, the padding word and the high callback
area. These all avoid both the arena and the node frame. The
same separation works on a failed append, where the register
holding the control pointer and the caller base are unchanged.
The miss PC precludes any subsequent callback.

Split the return at row 4. For rows 2 and 3 the parent is
frame 1 and the tag is needed, with cost at most 2571. At
rows 4 and above the parent is distinct from frame 1, the
tag is unnecessary and the scan costs at most 7n+10. Use
the same outcome in either case. On success it supplies the
frame conditions and updated arena. On a miss it supplies
a stop with no outgoing callback. This consumes only the
return portion of the production charge.

A matched row writes its cursor before hashing. This changes
neither the length map nor the active row's START, END,
limit, parent or modulus. The cursor word is below the arena,
so the charged account transports both banks and every link.
Consequently the returned pair can be saved using the post-scan
account. A row with no match writes STEP instead and resumes
the seek with the same lengths and the next base scan index.

For a tip at or beyond count/2 use the existing leaf segment.
Its frame suffices for the arena proof since the conditional
child-pointer obligation is empty there. Its parent cannot
be frame 1. The returned frame and arena therefore follow
with the original tip cost of 103+7n ordinary and the layer's
one or two hash blocks. There is no indexed miss at a tip.

## Frame readback during search

Separate the fixed fields of each node from the evolving
END and scan state. At every index from 1 to count−1, retain
the list start, limit, modulus, child, parent and the span
of the triple for tips. For nonroot indices keep END at
the address of the next record. The root is never appended
by the lower search. STEP and CUR are handled separately
since the seek loop changes them without changing lengths.

For initial readback use alignment and the installed 32-bit
fields. Each list starts below 0xfcf000 and so does its
limit by the 72-byte allocation stride. The modulus fits
32 bits. The shifted heap indices fit since count ≤ 1984.
For a tip the installed leaf number is below count/2 by
the lower tip index theorem, including the 32 short HT1
tips. Adding 72 times that number to 0x80000 gives a
doubleword-aligned triple wholly below the frame base.
These are arithmetic bounds independent of any hash values.

Reading the current and parent frame gives the pending slot
and the modulus needed by the hash routine. A free slot
lies wholly in the arena and both frame addresses lie below
it. At rows 2 and 3 the parent modulus is 124, 78 or 90
according to layer, and the limit is the head-array base.
Thus the frame invariant and control registers supply the
save preconditions for all nonroot rows.

Frame addresses are 64 bytes apart. Equality between two
frame addresses plus offsets below 64 therefore forces both
indices and both offsets equal. The fixed-field reads use
only doublewords 0, 8, 16 and 40. In particular, changing a
cursor at offset 24, even in the root, preserves these reads.
For a successful return only the saved row can change its
first doubleword. Preserve the lower half and advance the
upper half by 32, which equals one record stride.

All bytes in a node frame are between 0x92000 and 0xb1000
(exclusive upper endpoint), disjoint from the callback's
control region. The callback frame therefore preserves even
the separate scan state. At a nonroot seek the machine tests
END against LIMIT, which compare exactly as length and
capacity since each uses the same base and stride 32. LEFT
is zero exactly at tips since a valid child address is nonzero.

## Alternating child frames

For step d in row i let the supplier be 2i + d mod 2 and
the partner be 2i + 1 − (d mod 2). The two frame addresses
form one aligned 128-byte block. Flipping bit 6 exchanges
the addresses. Reading the low bit of STEP selects the same
supplier as the draw arithmetic, so the descent and the
return agree on both child indices. This uses the sibling
calculation of Uniform2752JoinSiblingAddr and the parity
calculation of Uniform2752JoinSides.

For one parent write d for its installed step. When ready
to request a draw, the supplier length is floor(d/2) and
the partner length is width(d). On successful production
the former increases by one. Until the row is exhausted
these lengths do not change. On exhaustion increase d by
one and exchange roles. The old partner length then equals
floor((d+1)/2) and the old supplier length equals width(d+1).
Use the same length relation for the root. The root stores
a chain pointer in its cursor, while lower rows store a list
address and track a numeric sweep count. End-of-list is a
valid nonzero resume cursor, so the numeric offset may equal
the full partner length.

Once a child returns there are floor(d/2)+1 live entries
on that side. The capacity bound gives d < twice the child
capacity, so d+1 fits the low 32 bits of the scan word.
A match replaces the high half with the next partner address,
also fitting 32 bits, without changing the step. An exhausted
scan stores d+1 and clears the high half. Positions at the
end of the partner list are below the arena ceiling by the
same capacity argument as the limit.

## Scan state between calls

For each internal nonroot row there are two persistent cases.
An idle row has a zero cursor, the lengths before a draw and
swept count start(d). A suspended row has a cursor at partner
record r, lengths after the draw and swept count start(d)+r.
Starting from empty lists all such rows are idle at zero.
A match installs the suspended case at r+v. Exhaustion installs
idle at d+1. Both statements follow from the scan charge,
the control-word writes and the two length transitions.

During the return of a child the parent temporarily has its
old control word and one additional child. Retain the other
rows and handle the parent at offset zero with the same
scan lemma. For every different row, the scan write is at a
different address and neither of its child lengths changes.
The root uses a separate invariant for its bucket cursor.

For resumption at a saved position the cursor is nonzero
by the arena lower bound, including when r equals width.
When returning from a child, the parent instead begins with
r=0 and the address of record zero in its partner. These
two paths enter word 24 with identical register conventions.
They give the row bounds from the child frame spans, the
list bases and the post-draw length inequality. No bound on
the number of hash replies is used to determine the step.

## Common search state

Combine the frame readback and arena with the control base,
root, lazy mode and five hash port values. A register-only
change by the seek routine preserves all these fields.
The scan-state store changes the sweep count but no length.
A successful save increments one length and returns to word
18. The callback restores the root, pass and radix from the
snapshot and reinitializes the remaining ports. Its memory
guarantee preserves the frame readback and both indexed
banks. Keep the step and cursor of each internal row as
separate conditions so a nonroot child can return while its
parent is between the idle and scanning cases.

## Assembling the search

Use two remaining balances. The block balance is twice the
number of unfilled slots. The ordinary balance at depth d and
phase f is work minus the account cost minus 200000 minus
64d+f (subtract the whole sum). The fixed 200000 covers 40
and setupCost in every layer. The account bound leaves at
least 252 times the total number of slots, so even using the
loose depth bound 1984 and a phase up to 38, more than 1000
ordinary units remain. This keeps natural subtraction exact.

| Point | Depth | Phase |
| --- | ---: | ---: |
| Fresh root | 0 | 38 |
| Pending root callback | 0 | 38 |
| Seek nonroot | d | 0 |
| Start leaf | d | 6 |
| Start partner scan | d | 16 |
| Draw after an exhausted scan | d | 34 |
| Saved child returning to parent | d−1 | 0 |

Fresh root descent takes 13, within 64−38. A fresh nonroot
descent takes 18, even after phase 34. A resumed scan takes
15 to enter, and a child return takes six. Both fit phase 16.
An unsuccessful scan pays 4v from the account and 18 from the
phase change. A successful scan pays for its hash and save
and keeps 400 spare, enough to remove one level and reset
phase 16. A tip costs 103+7n against a credit of 512+7n,
again enough to remove a level and reset the phase. A full
row costs five and ends the run. A failed indexed append
uses the same bound as successful production then stops.

From a returning indexed child the cycle costs at most 34
and exits to the fresh root or to a callback, both phase 38.
From a pending callback the cycle costs at most 38, covered
by the separate 56 of orientation allowance, and needs no
phase change. Only the initial leaf and pending callbacks
are external entry points. Between those entries induct on
the strictly decreasing ordinary balance, composing fixed
segments and the transfer and padding equalities.

For the induction use a segment ending at the next stop.
It carries the balances left for every possible resumed
state. Prepending a segment adds its two costs, composes the
two transfer relations and preserves the padding word by
transitivity. A terminal miss may discard all remaining
balance since resumption there is impossible. The search
claim is stronger than required in that the segment itself
does not need the environment until the callback.

A stack records the idle ancestors of the current frame.
At the root require only a zero cursor and the two lengths,
since its comparisons are charged by the separate bucket
budget. At every other ancestor require idle and a free
output slot. Push when descending, and pop the immediate
parent before accounting for the child's new slot. Every
earlier ancestor has smaller index than this parent. Its
own sweep count and both child lengths are unchanged.

The stack starts with depth one at a supplier of the root.
Each descent at least doubles the frame index, so the
weaker bound depth ≤ index is inductive and suffices for
the balance estimates. The installed first leaf has index
512 or 1024. For the initial stack follow the even child
at every step from the root, using the empty length map,
zero scan words and positivity of nonroot capacities.

Group the induction cases by the program counter and phase.
At a nonroot seek all rows are persistent. After a failed
scan the current row is specifically idle. At word 24 every
other row is persistent and the current row is scanning.
On a successful return to word 18 pop the stack and carry
the parent's zero control cursor, new lengths and, for a
nonroot parent, its free slot and sweep equation. For the
root carry the tag read from the freshly stored child at
index floor(d/2). The sibling lengths identify this index
without any assumption on the saved hash value.

At index one the stack has depth zero. The saved label is
at offset 24 of the supplier record numbered floor(d/2).
Frame readback supplies the child and peer addresses and
the peer limit. The two resident banks and the forest give
the root scan preconditions. If the selected chain is empty,
the cycle increments the root step and swaps the two roles.
Otherwise it stops at a callback. Every resumption has the
same lengths, frame readback, remaining chain and account.
The identical cycle argument applies to a resumed chain,
with its larger entry allowance.

The initial leaf gives the entry invariant with at most
2C blocks and ordinary balance at most work−200000. Substituting
the three setup sizes verifies 40+setupCost ≤ 200000. The
offer loop's padding count is the natural value of the
preserved padding word. Thus the segment and initial entry
instantiate OrientedSearch and OrientedAfter, and the
existing oriented supply theorem applies uniformly to the
three layers.
