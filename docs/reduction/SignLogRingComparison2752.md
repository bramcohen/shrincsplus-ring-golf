# Ring to owner comparison at 2,752

## Approach

Start with a physical ring call after HT0 and a normalized owner
call at its one-instruction jump to the ring. Compare the inputs read
by the row and menu loops. Neither stale scratch space nor an unused
record suffix is part of the comparison. Keep separate prefix lengths
and lower memory frames for the two executions.

## Estimate

The metadata loop has 46 iterations. It stores two 16-bit indices
and three bytes per row. This gives 322 observed bytes, omitting
46 old top bytes. The ordinary rows use 2,049 columns at most.
The first row seeds its columns. Later rows read two columns in the
other buffer, retaining three limbs of each label. The final copy
uses 45 records of three limbs each. These are finite bounds on
the comparison work. A signing budget still requires separate
estimates for the menu and offer loops.

## Proof

The words at 4360 and 4368 determine the shifted bits and position
by induction on the row index. At each row, both 16-bit writes
and the side bit are consequently equal. Cap and digit bytes come
from the loaded table and the common paid decode. Byte seven is
unchanged by all five writes and must be excluded from the equality.

The menu consumes a selected entry only below its live end. Match
its root pointers and child links on the selected path. Match the
chosen half and quarter pointers, their adjacent records, and the
winning digit records. The shared query and target determine the
draw. The pass and twin fields decide the veto. A paired selected
callback then uses the physical head and path bounds as described
in SignLogOwnerSlots2752.md. At a miss, independently follow each
retry cut to the log as in SignLogOwnerReturn2752.md.

The metadata, copy, and selected-read statements are local lemmas.
A complete comparison also needs execution proofs establishing the
reads at each live entry and reaching corresponding callbacks.

## Decoder input agreement

Use the field decoder's table read theorem on both sides. The five
windows occupy 510 + 510 + 2890 + 4050 + 510 = 8470 bytes from
0xffc000. The radix is the word at 16776328. The independent check
in scripts/SignLogRingComparison2752.py verifies all six windows.
The initial high frame transports them without comparing the code
images. Equal digest limbs fix the route word and the two indices
of the serialization. Compare only 46 digit bytes. The last word
has padding that may depend on its previous contents.

### Live records at an offer

Use the START and END words of each frame to bound the occupied
32-byte records. Compare the two label limbs and packed child pointers
of an occupied record. The last word need not agree. A physical
witness for each selected child and sibling places that pointer in
an occupied prefix. Only the two registers at the root need comparison
before following the path. Induction then gives the same root of the
opening on each side. The first two metadata records supply its selectors.
Keep the opening sibling triples, nonce and winning marks separate
from this comparison, since they use other storage.

### Transport of ordinary row fragments

For a short instruction trace starting at or before 0x6cf8, allow
40 additional instruction positions above that address. All 195 words
starting at 0x6a8c are shared. For an ordinary step from PC p, check
that every possible destination q is at least 0x6a8c and less than
0x6cfc + 4 floor(max(0,p - 0x6cf8)/4). Thus an initial upper bound
of 0x6cf8 can increase by at most four per step. A trace of length
at most 40 remains inside the checked window through its last fetch.
HASH calls have a separate rule for valid arguments and one block.
Composing the two rules adds the block and ordinary charges separately
while preserving the prefix ending at the same state.

### Row cost

The seed call costs 19 ordinary instructions before HASH and five
after. The pair call costs 21 before and ten after. The link call
costs 14 before and ten after. The latter two each pay three extra
cycles for REMU. Their respective ordinary costs are 24, 34 and 27.
The path test with its optional three stores costs at most four.
The guard and its optional four stores cost at most five. One more
branch reaches either the commit or another link. Thus each repeated
link including the tests costs at most 37. Charge ten for the initial
tests even when no link is needed.

A column starts with three instructions. The child-address branch
adds at most 17 before the pair call, since each reduced child index
costs at most three and the gather costs eleven. The seed branch skips
the gather. Thus the first call and its setup cost at most 54. Adding
the initial ten tests and six commit instructions leaves 70 ordinary
cycles plus 37 for each link. The per-row setup and swap require at
most 28 and nine, respectively.

At width w and degree n the column work totals w(70+37n).
This equals 33w + 37w(1+n). Using 2,049 for every row width,
the ordinary allowance for k rows and b blocks is therefore
k(37 + 33 × 2049) + 37b. With 44 rows and at most 807,293
blocks it is 32,846,617 cycles. Metadata and the final short copy
add at most 993 and 5,577, respectively.

### Indexed child arrays

Apply the shared 390-cycle head clearing routine at 0x3be8. Owner
frame 1 points to frame 2. The two limit fields at offsets 8 and
72 from frame 2 are the two array bases. The inventory gives an
eight-byte aligned start plus a multiple of 32 for each base and
bounds it between 0x104000 and 0x800000. The two 512-byte clears
therefore preserve the entire frame table below 0x103000, the low
inputs and the high tables. A zero-length inventory update at frame
1 recovers the same inventory after the routine. These bounds alone
do not establish disjointness from other live records.

### From the row copy to owner selection

The first seven instructions at 0x6d8c are common to the two images.
The setup and each clear turn have three instructions. A turn may jump
backward on its final branch, but never advances by more than four bytes
per instruction. Check that bound by decoding the first six words and
check the final jump separately. Transport the setup and each turn
with a prefix stopped at neither owner exit. Keep the old steps at
the same time so determinism transfers the flag and memory conclusions
of the existing clear theorem. For N owners this costs 4 + 384N ordinary
cycles, at most 24,580, with zero hash blocks. The ring allowance of
45,051,910 therefore covers both the 32,853,187 bound up to the copy
and this clear. The next PC is 0x7164.

### Capped owner installation

Use the same three tree entries and the same row loops as in
`SignStoreOwnerTree`. The prologue loads 1,150,000 into x8 and
the row setups load 32 and 4 times the reserved record count
into x16 and x17. The levels with 2, 4, 8 nodes now reserve
12,250, 2,640, 1,250 records per node respectively. Keep the
other levels and the moduli unchanged. After the last row the
third instruction of the six-word finish calls 0x3be8.

The script `scripts/SignLogOwnerRows2752.py` checks the loads and
calls in the capped image. For each node with base A and capacity
C, records lie in [A,A+32C), with the next base A+72C. Thus the
512-byte index starting at A+32C for either child is disjoint from
all record ranges since 40C ≥ 512 there. Both children have C =
12,250. Their heads start at 0x163b40 and 0x23b090. Summing the
row lengths gives exclusive heap ends 0x4c9520, 0x4e3c20 and
0x562520 at heights 4, 5 and 6. The maximum fits below 0x800000.

Use `Schedule` to recover every stored node from `RowsTrace` with
the revised capacities. Check `SetupFields` separately to recover
the unchanged modulus at each inner node. The initial inventory is
needed before the call, when all list lengths are zero. The shared
clear then preserves the inventory without a memory-equality
assumption on the heap.

### Stopped execution from ordinary steps

Consider ordinary execution starting at either owner stop. Up to the
next ECALL it stays in five intervals, specified by start PC and word
count as (0x11cc,40), (0x1368,4), (0x1450,4), (0x3bd4,5), (0x8ce8,12).
The last interval appends a failure and jumps to retry. The helper
at 0x3bd4 requires a valid return PC in x3. Entry by the JAL at
0x11d8 sets it, and the helper preserves it through the JALR.
Outside that helper, x3 is unrestricted. Check the 65 words directly,
allowing ECALL as a boundary because ordinary execution cannot cross it.
Thus an ordinary run ending outside these intervals never passed
either owner stop. This gives a stopped prefix for the entire setup
from 0x7164, including its indirect return from the separate head clear.
The three costs are 808, 1,584 or 3,129 plus 390 instructions.

### The separate guard byte

The 46 metadata entries use bytes 5120 through 5165. Instruction
87 of the row block loads byte 5166 directly from 4096 + 1070.
The final packed decoder word at 5160 has 56 determined bits, so
it covers the extra byte. Byte 5167 remains unrestricted. Preserve
the guard equality separately from the 46 metadata records. In the
same step carry the two seed words at 16 and 24 from the entry.
Together with the equal header and zero pad this fixes the inputs
read by the seed packet before hashing.

### Packet and result comparisons

At a seed call compare x4 and the two seed words. At a pair call compare
x28 and both triples in x13 through x18. At a link call compare x28
and the first triple. The packet stores cover offsets 8 and 24 through
56. The other words at offsets 0 and 16 are the common header and pad.
Compare all eight words at the ECALL. The same answer supplies three
words at 4160, 4168, 4176. Seed uses the first two. Pair and link
also need the same radix in x3 for the remainder instruction.
The radix after seed is 135, after link it is 131, and the pair
retains its incoming radix.

### Paired conditional writes

At PC 193 the sibling test compares x28 with x29 and optionally writes
the current triple at x30. At PC 197 the guard test compares x28 with
x31 and optionally writes the triple at 8192. For either test and any
address, equal old values imply equal new values. At a matching serial
the three new lanes agree independently of the old values. Thus each
later test preserves every equality already established. Off-packet
words also survive each hash call. Iterate this argument downward from
the column's maximum serial to its base, taking a unary call exactly
when the current serial exceeds the base. The last test pair is included.

### Accesses to the preceding row

For column i of a non-seed row j the two source indices are
2i modulo 2,049 and (2i+1) modulo 2,049. If the next width is
2,049, the residues are in range immediately. Otherwise the next
width is twice the current width, so 2i+1 is strictly smaller.
The three loads from each index read offsets 0, 8, 16 of its
32-byte record. Compare these six words and x3 at entry to the
pair call. The fourth limb of each record is immaterial.

### Completed columns

After i columns compare the first i triples of the destination buffer.
Each non-seed column can still read the entire active source buffer
because every intervening store either leaves a word alone or writes
the same value in both runs. At instruction 203 the next destination
is exactly the record at index i. The six-instruction commit writes
three lanes, advances the pointer and counter, and branches according
to the common width. Prefix induction therefore extends the comparison
to i+1. Carry forward every successful sibling and guard comparison
using the same preservation statement. After any positive number of
columns the two radix registers agree, including in the seed row.

### Alternating rows

The sibling serial uses halfword 1 and byte 6 of the current metadata
record. The guard serial uses halfword 0 and the guard byte increased
by 13. Equal bytes 0 through 3 give equal halfwords by looking up bit i
of halfword k in byte 2k + floor(i/8), at bit i modulo 8. On row 45
the guard serial is nonzero, so the first row requires no source buffer
or initial radix assumption. Every row has positive width. Its last
column and the nine-instruction swap therefore supply both the radix and
the full active source for the next row. Induct down from row 45 through
row 2. The result includes the final buffer and each in-range selected
triple. To use it for all records one must still supply the column and
degree bounds for the requested serials.

### Coverage of requested serials

Start with an owner index below 2^d, for d from 4 to 6. At step j the
current index is below both 2^(d+j) and 2,049. Doubling it and appending
one bit produces a number below both 2^(d+j+1) and 4,098. Toggling the
last bit stays within the same bounds. In either case one conditional
subtraction of 2,049 gives a valid column. The halfword stores are exact
since every reduced column fits in 16 bits.

For the serial within a column, use the four digit bounds in each
ordinary alphabet word. The first eight digits have maxima 7 and 6
in groups of four. The next 24 have maximum 8, followed by 12 with
maximum 7. The guard alphabet gives bounds 11 and 13 at indices 44
and 45, and bounds its remaining byte at index 46 by 22. Row 45 runs
through serial 35, covering the sibling digit and the guard digit plus
13. The comparison only uses the individual bounds.

### From the copy to the seek

The sibling copy at index i reads 8288 + 32i, which equals the address
of row i+2. Its guard source is 8192. The label source is buffer 2 at
the end of row 2, and its width is 8 times the owner count at every
supported depth. Copy three lanes from each record. The label destinations
lie in [0x44000, 0x48000) and the packer records in [0x70000, 0x80000).
Menu clearing and tree installation preserve both intervals. Keep the
actual copy results on the same executions used for the budget, since
two existential prefixes alone would not identify the stored data.

### Matching the empty inventories

Keep the row allocation witness before the indexed head clear and the
memory equality on addresses below the end of the frame table. For a
frame j in a row starting at i, the record start is the row base plus
72 times the row capacity times (j-i). Its limit is the start plus 32
times the capacity. If j is outside this row, advance the base by the
whole row allocation and double i. The same schedule and initial base
give the same starts and limits on the two sides. The clear preserves
the table and zeroes each of the 64 head slots for each child of the
root. All counts are zero. Consequently the occupied-record comparison
holds vacuously, and the initial frame cursors agree because both are
zero. These facts put no constraint on unused record suffixes.

### Paired indexed operations

Reuse the indexed scan and append traces in SignLogHeadPartner2752 and
SignLogHeadAppend2752. Require chains with the same list of live record
addresses and terminal slot. A scan of the empty list takes the advance
return. Otherwise both scans return the first address plus 32 and save
its link address in the cursor. Each scan takes at most 13 instructions.
For append, a length of 256 already forces rejection. Below that limit
both comparisons use only the two occupied label words and the two
candidate registers. If the candidate agrees, both sides reject. If
all labels differ, both write the same 32-bit pointer at the terminal
slot. Each walk takes at most 2,560 instructions. The two instruction
counts need not be identified.

The indexed dispatch adds seven instructions before the bounded walk
and changes x9. The stored candidate and its two comparison registers
survive. A successful walk appends the candidate address to both lists
and moves their terminal slot to that address plus 28, provided the new
record has an empty link separate from the previous terminal slot.
On rejection both lists keep their original terminal slot.

For each child, index the 128 buckets by k. A bucket points at byte
offset 4k in a 512-byte region aligned to eight bytes. Its containing
word has index floor(k/2), below 64. Both halves of that word are zero
after the clear. Thus each 32-bit access is valid and reads zero,
which initializes an empty chain ending at its own head address.
The common limits make those terminal addresses equal across runs.

For the other buckets, it suffices to track pairwise distinct terminal
addresses. Every nonterminal pointer is nonzero, while the written slot
was zero. Thus it cannot be any nonterminal on another chain. It cannot
be the end of another chain by distinctness. The 32-bit store therefore
preserves every other chain, including one beginning in the opposite
half of the same word. For the next step, the fresh record link must
differ from all old terminals. A rejected candidate needs no freshness
argument to preserve the table.

To compare the modulus at an inner index j, use the row trace itself.
The active row starts at i and contains i frames. If j < 2i the
modulus is the first entry in the remaining schedule. Otherwise drop
that entry and continue at 2i. The schedule check rules out an empty
list while i ≤ j < count. Later rows preserve every earlier inner
frame, and the final clear preserves all 128 frame positions. The two
reads at offset 12 therefore agree even when several distinct moduli
satisfy the fit predicate.

A successful partner scan writes the link address p + 28 into the
root frame cursor. For an occupied record the address is nonzero
and below 2^32, so truncation and zero extension preserve it. The
cursor is below 0x104000 and each record link is above that boundary.
The cursor store therefore preserves the remaining chain. Subsequent
selection starts at that link and sees exactly the remaining suffix.

At append dispatch the frame is child 2 or 3, so its parent field
is the root and its limit field supplies the bucket base. A register
index k below 128 shifted left twice gives exactly 4k. First scan
uses the same address rule with x8 as frame and the saved label as
index, provided that the root cursor is zero.

For a frame with room, the pending record is at END and its link
at END + 28, strictly below LIMIT. A chain ends at its bucket head
or at the link of a member. The head is at least LIMIT. Each member
in this frame has index below the current count, so its link is below
END. This proves separation from every terminal of this frame with
no pairwise comparisons between records. The pending link must
already read zero at dispatch.

A root scan can change only the word at 0x101058. No frame starts
there, since frame starts differ from 0x101000 by multiples of 64.
No occupied record intersects that word either. Both inventories
retain their old counts, common starts and common live triples.

The tag used by the root is the 120-bit field modulo 128.
Since 128 divides 2^64, its value is the low limb modulo 128.
Thus live label agreement fixes the bucket. Require the 32-bit
tag at offset 24 to represent this value for each supplier, separately
from the common triples used by the callback. Writing offset 28
preserves that tag even though both fields occupy the same word.

### Owner dispatch sites

Use the three offsets from the search entry checked in
scripts/SignLogOwnerRows2752.py. At +152 and +528 the call adds
one instruction, giving bounds 14 and 2568 for scan and append.
Both calls set x1 to the next instruction and leave the other
inputs intact. At +600 the single unconditional jump goes to
the owner's miss at +1156. On a nonempty root scan, the return
address is +176 from search entry. An empty scan takes +204.
Append success takes +576 and failure takes +1156.

All four destinations lie outside the five owner stop windows.
Apply the ordinary prefix lemma to each path independently, using
the common destination only to verify that exclusion. Each execution
therefore gives both a stopped prefix and an ordinary cycle charge
without identifying the two step counts.

For the first scan combine the common supplier tag and the opposite
head table. Frame bounds validate both pointer reads. Occupancy
validates the tag load. At a resumed scan, use the saved suffix
instead of the bucket head. In either case the selected list is
common. On a match retain its tail under the new cursor. On an empty
list both machines reach Advance with the same inventory.

At append, take each candidate address from the next free record of
the same child. Common starts and counts give equal addresses. Each
stored chain member lies in that child's occupied prefix, so both
comparison limbs agree. The calling jump and parent load change only
control and x1 and x9. Carry the two tables through those instructions
by unchanged memory. Match both returns and extend the common table
only on success. END advances later, after the return.

The scan preserves both complete bucket tables as well as the
currently selected suffix. For a head or link address at least
0x104000 the aligned word is still above 0x101058. Its pointer
therefore survives the cursor store. Induction on each chain keeps
the same links, members and terminal. Frame START, LIMIT and MOD
are also unchanged, since their aligned words are at offsets 0 and
8 and the cursor write is at offset 24 of the root.

### Scope of the owner comparison

| Result | Assumptions still supplied by the caller |
| --- | --- |
| `ComparedSearch.initial`, `InitialPair.buckets` | Two executions at search entry from the charged ring comparison |
| `table_step` | Two child dispatch states, room at END, zero pending links, common bucket table, live members and equal candidate limbs |
| `first_scan` | An occupied supplier with its stored tag, empty cursor, common opposite table with live members |
| `resume_scan` | A common occupied suffix at the saved link, and both scan entries |
| `Buckets.off` | A write confined to the root cursor word and valid member addresses |

The local call results include the jump to the shared routine and stop
at the return address. The surrounding search must still supply the
child computation, move END on a save, and preserve the suspended
search across a continuing callback. The local cycle bounds alone do
not establish the total search budget.

### Commit after a saved append

The common three-word block at seek + 576 computes x8 + 32,
stores its low 32 bits into the END field and tests x7.
On the paid path x7 is zero. The displacement is −512 from
seek + 584, so the next PC is seek + 72. The block costs three
ordinary steps. Room at the pending address places the new END
at or below LIMIT, below 2^32. START in the other half of the
word is preserved. The only aligned address touched is the
frame base, outside all live records and indexed links.

With both machines at the saved return, assume the pending triples
agree. The three-step commit changes no live label or child word,
including those of the pending record. Apply the paired inventory
append to the two frame updates. This yields the common count
increment at the chosen child and common live triples up to the
new ends. The caller must provide the inventory after the link
store and before this commit.
