# Selection in the 2,752-byte sign image

An unrefereed paper proof for the
[sign image](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignImage2752.lean#L322-L350)
at `a37ff80d8f24f108da3adcf070232593c1848c4c`.
The same selector handles three things that matter to
[Signer slots](Uniform2754WorkerThreeSignerSlots.md).
It keeps the descendants of a successful match, rules out
a second source of their values **among the entries actually
made at their respective sites**, and supplies the pointers
for the reverse writer.

## 1. Statement

Consider one invocation of a tree routine returning x10=1.
Use its chronological execution and the fixed hash table on
that execution. For HT start just after generating the endpoint
triples, with the original tree number and return link saved.
For owner start with the packed position. Assume the following.

1. The endpoint triples of HT are present at the indicated
   addresses, each label below `2^129`. The menu in an owner
   invocation supplies the next requested root and the ordered
   two half pointers in the given slot, preserving earlier
   entries and their descendants. Section 3.1 verifies this
   interface for the actual menu under its cache and input
   conditions, including the number of final requests.
2. Each offer callback receives the two ordered values,
   and returns 0 to continue, 1 to accept or 4 to stop.
   The menu and callbacks satisfy the frames in §2. Use actual
   one-block replies with [`writeHash`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Riscv.lean#L174-L181).
   Use an uninterrupted return from this invocation. Its
   caller supplies the live inputs at entry. Neither success
   of a preceding scan nor preservation by a later invocation
   is needed for this local conclusion. There is no bound
   here on the time to find the return.

An **examined entry** at a nonroot heap index j is a completed
append to j's list, whether or not its pointer reached a final
list. In particular a tip includes its nonce and the requests
made to complete it. A reuse adds no such entry. The root
keeps offers instead of entries.

Take the two returned pointers and recursively both children
of every selected join. Then all of the following hold.

* At every nonroot index j there is one selected pointer. It
  is in the list of j. If an examined entry at j has the
  same **two-word value**, it is that pointer's entry.
* Every selected internal entry has the ordered children used
  in its own request. Every selected HT tip carries its actual
  nonce, and every selected owner tip has the two actual
  pointers supplied by the menu. The selected pair at every
  join, including the root, has equal matching residues.
* For HT0, HT1, HT2 and owner the returned pair is the first
  pair on which the callback returned 1. The final offer is
  included in the history. HT3 has no callback.
* Repeating the invocation with the same effective inputs and
  answers through this prefix gives the same selected records.
  This includes changes in data that are never read in the
  prefix. Section 6 gives the precise replay qualification.

Consequently examining **more** values than the ones released
causes no extra choice of target at a matching site. This
argument neither identifies a value at another site nor
covers a request never made in this invocation. The latter
case needs the separate probability argument. The statement
is local to this hash and this successful execution.

The older [search definitions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29SrSpec.lean#L123-L164)
suggest the list invariant. They cannot be applied unchanged.
For example [`agree`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29SrSpec.lean#L86-L99) tests low
bits, while the actual tables include 17 and 131. The width
[`mTop 1`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29SrContext.lean#L12-L17) is 1064219 and the
[actual width](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L444-L448) is 1090041,
as relevant to [`mTop_one_ne`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752OffersTree.lean#L59-L71).
Also [`batchP`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29SrSpec.lean#L248-L262) completes
its left child before the right. The emitted code completes
the heap in descending order. We use its actual order below.

## 2. Layout and registers

Use [`tree`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L906-L934) with
[the actual tree generation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L632-L663)
and [`owner_tree`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/owner_image_2752.py#L132-L155)
with [its launches](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L886-L905).
The following addresses are hexadecimal. Begin is after
the leaf call in the four HT routines and at entry for
owner. Seek is the common entry to selection once the frames
are initialized. The end column is the **exclusive byte
end** of the array reserved for entries and pointer lists.

| Tree | Begin | Seek | Offer callback | Frames | Sum of nonroot caps | End |
|---|---:|---:|---:|---:|---:|---:|
| HT0 | 3758 | 3954 | 2648 | 1023 | 95406 | 74d0f0 |
| HT1 | 41fc | 4428 | 2c10 | 1983 | 101520 | 7b8880 |
| HT2 | 4d28 | 4f2c | 316c | 1023 | 101064 | 7b0840 |
| HT3 | 5818 | 5a3c | none | 823 | 59570 | 4d7210 |
| owner 4 | 74c0 | 7798 | 20ec | 31 | 47930 | 44e850 |
| owner 5 | 7c28 | 7f7c | 20ec | 63 | 49434 | 468f50 |
| owner 6 | 840c | 87e0 | 20ec | 127 | 56634 | 4e7850 |

In each case there are n tips at one-based indices n through
`2n−1`. Use [the HT initialization](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L440-L552)
and [the owner initialization](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/owner_image_2752.py#L14-L97).
For HT, control, frame base and list base are `0xb2000`,
`0x92000` and `0xc0000`. For owner they are `0x100000`,
`0x101000` and `0x104000`. Both frame bases are divisible by
128. A frame at index j starts at base plus `64j`. The parent
pointer uses `j/2`, and LEFT uses `2j` at an internal vertex
and zero at a tip. XOR of the child frame address with 64
gives its sibling frame. The HT tip triple bank
`[0x80000,0x80000+72n)` ends before the frames. In owner
search the menu bank `[0x80000,0x80000+8192n)` ends at or
before control. In particular the two banks can be reused
in their different invocations.

For a nonroot site of cap c, starting at address A, read the
following as byte pointers. The root has c=0. All the indicated
pointer fields are 32-bit unsigned. Header is 64-bit.

| Offset | Name | Initial value or use |
|---:|---|---|
| 0, 4, 8 | START, END, LIMIT | A, A, `A+32c` |
| 12, 16, 20 | MOD, LEFT, PARENT | modulus, left child, parent |
| 24, 28 | STEP, CUR | both zero |
| 32, 40 | HEADER, TRIPLE | header when present, HT tip source or owner index |
| 44 | COMPLETE | set on finishing the first list |
| 48, 52, 56 | OUT, USED, STOP | `A+64c`, `A+64c`, `A+68c` |

Each initialization increments A by `72c`. This proves the
table by summing the products of cap and band length. There
is space for `2c` entries of 32 bytes and c pointers of four
bytes, plus `4c` bytes of unused space. All word and doubleword
accesses are aligned. END and USED are exclusive. The whole
entry array spares the mark buffers starting at `0x800000`.

At Seek, x3 is control, x6 the root frame, x4 the current
frame, x7 the phase (initially zero), x26 the accumulated
duplicate flag (zero), x27 the constant 131 and x28 the last
frame. [`_ports`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L554-L561)
sets x5=0, x10=8192, x11=64, x12=8256 and word 1 of the
request to the tree number, or p for owner. In particular
[`PACKET`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L101-L108)
is `0x2000` in the signer tree routines. In each
[owner entry](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/owner_image_2752.py#L143-L150)
the six words starting 24 bytes after Begin set x5 to
zero, x10 to 8192, x11 to 64 and x12 to 8256, load p at
x3+8 and store it at 8200. The respective first PCs are
`74d8`, `7c40` and `8424`. The root control
area holds the link, tree number and offer counter. In HT0
through HT2 the initial counts are 898520, 1090041, 1328199.
For owner the count is 722181.

For the callback require preservation of x2, the control
area including its saves, frames, entries, source triples or
menu and all other still needed inputs. The caller restores
x3, x4, x6, x7, x17, x18 and x26 through x31 and sets up the
ports again on a continuing return. For the menu require x2,
x3, x4 through x12, x26 through x31 and the tree word at 8200
to survive, allowing x1 to be the local link, and require
the new value also in x15,x16. The menu may modify its cache
and scratch including the request and reply, and fill the
designated destination. These conventions can be read at
[the menu call](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/owner_image_2752.py#L97-L130),
[save](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L741-L760) and
[restore](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L845-L870).
In particular no assumption about preserving x13 through
x25 is built into a continuing root callback.

## 3. What an append records

Let `λ(a,E) = (a mod 2^E) + 2^E · (word₂(a) mod 131)`, with
zero-based word numbers. The value in the entry is below
`131·2^E`. LO, HI occupy the first 16 bytes, L and R the
next two 32-bit words. LABEL and TWIN are the remaining two
32-bit words.

### 3.1 Leaves and joins

For HT, let `H = floor(log₂(2n−1))`, namely 9, 10, 9, 9
respectively. The first index of heap depth t is `2^t`.
At [frame installation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L468-L551)
x13 doubles and x14 decrements on each crossing into the next
depth. Their values there are `2^t` and `H−1−t`. At a tip j use

    i = j−2^H           if j ≥ 2^H
      = j+n−2^H         otherwise.

These are precisely the leaf numbers of Signer slots §4.1.
The tip source pointer is `0x80000+72i`. For the next entry
[`_tip`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L563-L598) uses nonce
`(END−START)/32` in x17. The three pairs of low words and
their three high bits go into the one-block request of
[Upper verifier trace](Uniform2754WorkerThreeUpperTrace.md) §5,
equation (2), including this nonce at bit 33. At layers 1
and 2 the low 40 bits of the header survive, 2048 is added,
the four words of the first reply replace the six-word
payload with two zero words at the end, and a second call
is made as in equation (3). The register x17 is still the
nonce. Store it as L, with R=0. Project the last answer at
E=119 for these two layers and E=120 for the others.

At an owner tip x14 reads the index `z=j−n` from TRIPLE,
x8 reads END, and x13 is the byte offset `END−START=32i`
for entry i.
By the menu premise and [`_owner_tip`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/owner_image_2752.py#L97-L130)
its slot has the menu's projected value and ordered links.
The low byte is the matching label at modulus 256.

For the concrete image assume the marks, degrees, cache
initialization and frames in
[Lower inputs](Uniform2754WorkerThreeLowerInputs.md#32-cache-invariant)
§§2–3. One entry makes **exactly one** final owner root
request. The tip has one menu call and no HASH instruction.
At [menu entry](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L741-L765)
x20 takes the old END, x9 takes z, and x21 starts at zero.
[Each side](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L766-L829)
installs its link at x20+16 or x20+20. A hit goes to
`next_side`. Misses can invoke the chain routine, whose
requests have low byte 231. In fact **every miss** runs
[these two stores](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L777-L783)
at `6e3c` and `6e40` before any chain call. They set
words 0 and 2 to `(p << 8) OR 231` and zero. The
[chain](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L865-L883)
writes packet words 1 and 3–7 at both the pair and unary
sites, leaving 0 and 2 alone. Its other stores are at x30
and x22 in the cache. Its only HASH sites are `70a4` and
`7110`, copies of the old `3104` and `3168` calls.
Both hit and miss routes advance x21 once, so the loop
ends after side one, even for two hits.
[The straight-line exit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L830-L864)
forms `Root.packet` from these links, calls HASH once at
PC `6fbc` and writes the projection at x20 and x20+8.
Here `6f78` and `6f7c` load the links into x6,x7.
The inherited `[3094,30ac)` block at `[6f80,6f98)`
is six LDs with offsets 0, 8 and 16 from x6 into
x13–x15, then the same offsets from x7 into x16–x18.
It issues no call. The two high bits and kind 1280
are installed before the four low-word stores.
The return at `7024` supplies the two words in x15,x16
and restores x8. The tip then compares older records and
advances END by 32 before it can return to `seek` or `resume`.

To use the cache induction of Lower inputs here one needs
only the tip indices in order. This follows directly at
[`seek`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L600-L608).
At this fixed site END starts at START. It is tested against
LIMIT before the menu and advances only on a completed
entry. The tip's list of usable pointers is copied from
these entries without further menu calls. Thus `0≤i<c`,
and each earlier index occurred once. This argument uses
no uniqueness of outputs or success of a later comparison.
The correspondence counts occurrences even if packets repeat.

For any nonroot join at depth t let `s=j−2^t`. With pointers
x17 and x18 from §4, [`_pair`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L679-L720)
places the following words at 8192. Word 1 was prepared
at the ports or restored after a menu.

| Tree | Word 0 | Word 1 |
|---|---|---|
| HT layer l | `512 + l·2^12 + s·2^16 + (H−1−t)·2^28` | tree |
| owner height d | `1536 + s·2^16 + (d−1−t)·2^28` | p |

Words 2 through 5 are the two values in order, two limbs
each. Words 6 and 7 are zero. The height is that of the
**parent being computed**. At the first parent on a path of
length `H−e` it is e, increasing by one per parent, and s
is the local path index after the shift. The owner uses length
d with no shortening. This is Upper verifier trace §6 or
[Ring and owner trace](Uniform2754WorkerThreeRingTrace.md) §3.2,
respectively. The reply projection has E=120. The L,R stores
use the same x17,x18 as the loads. In particular these links
do not have to be recovered by looking up equal values.

These headers also separate nonroot sites in this invocation.
The low twelve bits are 256 or 2304 for the two HT tip
stages, 512 for HT joins, 1280 for owner tips and 1536 for
owner joins. For HT, bits 12–15 give the layer and word 1
the tree. In the HT tip case bits 16–27 give i, which
recovers j by the two disjoint ranges above. For an owner
tip word 1 gives p below bit 48 and z above, since p is
below `2^48`. For either join bits 16–27 give s and bits
28–31 recover the height, hence t and j for this tree.
Here `s,i<1024` and the heights are below 16. The owner
height d is fixed in the invocation. This use of packet
fields alone gives no uniqueness of **answers**.

### 3.2 Matching an entry and removing duplicates

In the common `reduce` block x19 equals `E−64`. Shifts of
the second reply word by `64−x19` left and then right leave
its low x19 bits in x14. The third word is reduced modulo
131 in x15 and shifted left by x19. OR with x14 and the
first word in x13 give exactly `λ(a,E)` as the stored pair.
Let m be the parent frame's MOD. The code sets

    t = (((2^64−1) mod m)+1) mod m = 2^64 mod m
    LABEL = (t · x14 + x13 mod m) mod m.

This step uses the actual MOD table of §2. For a port
require the following two facts.

* Every parent modulus is positive. Its value is a power
  of two at most 2^19 or one of 17, 56, 78, 90, 120, 124
  and 131. In the first case t=0 and the sum is below m.
  In the second it is at most `130·(2^56−1)+130 < 2^64`.
  Thus [the product and sum](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L708-L719)
  fit before the last reduction. LABEL is the residue of
  the low E bits.
* At E=119 the parent MOD is one. The HT1 tip parents
  have heap indices 496 through 991 and the HT2 tip
  parents 256 through 511. Both ranges have this value.

Thus uniformly the test is agreement of the two
**low 120-bit parts** modulo m, also for the smaller tip
range. This is the residue needed by the slot argument.

[`twins`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L721-L744) clears the
new TWIN, then compares both full words against earlier
entries, starting at START. At the first equal value it sets
both flags and x26 to one. The owner tip uses the same
two comparisons and updates with the returned words.

Induct on END at this site. If no earlier entry has this value,
no flag needs changing. If exactly one has it, these are the
two entries whose flags must change. If at least two have it,
all older copies are already flagged. Setting just the first
and the new one suffices. So after every append

    TWIN(u) = 1  iff  the value at u occurs at least twice at this site.     (1)

This holds over **the entire list**, including the later
appends of §4. No entry is removed or overwritten in this
invocation. Only flags can change in earlier entries. In the
lazy phase x26 therefore says exactly that some list so far
has a duplicate. There is no test here on equality of just a
residue, equality of raw replies, or equality across sites.

## 4. Which pairs can be used

### 4.1 An interrupted search

Use [`_read`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L600-L677).
At a join in phase x7=0 write `STEP=2i+b`, `b∈{0,1}`.
The code seeks the next entry of child b (left is zero).
If CUR is zero the numbers of entries already obtained
from the left and right are `i+b` and i, respectively.
The supplying child therefore has i entries. No other parent
can request that child's next entry. The root needs no
append limit of its own.

For a port keep the control implication **descent in
phase zero requires CUR=0**. At the root `seek` jumps
straight to `join`, bypassing the cap test. At any join
a nonzero CUR branches to `have` before the child move.
Only with CUR=0 and x7=0 can x4 take the child address
and return to `seek`. A successful response
adds exactly one entry at its END and jumps to `resume`,
which recovers the parent and sibling using PARENT and XOR.
Now the supplying entry is number i and the partners
have indices `0,…,i+b−1`. At `have`, x20 is the supplying
address, x16 starts at the partner START, and x22 is the
partner START plus `32(i+b)`. On continuation of this same
step, x16 is instead CUR, the pointer just past the last
matching partner. The bounds on x20 and x22 are unchanged.

Each comparison advances x16 by 32, keeping it on this list
or at its end. On a match save CUR=x16 and put the two
pointers into x17,x18, supplying left first when b=0 and
supplying right second when b=1. The next entrance at this
step resumes without appending another supplying entry,
even when the previous match was the last partner. When
exhausted, increase STEP and clear CUR. This gives exactly
the two counts claimed at the next step. This argument
and induction from tips prove that only live entries are
paired and every stage either extends a list by one,
offers a pair, advances the scan or enters the full handler.
The cap test precedes every nonroot first-list append.
In fact `seek` requires `END<LIMIT` before dispatch. The
frame's END stays fixed while waiting for a child. At a
nonroot match [the request and stores](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L679-L743)
run through `reduce`, `twins` and `saved` before control
can leave the append. Both HT tip calls in a double tip
precede this same tail. The owner tip uses §3.1. Thus on
the successful execution no call producing a nonroot entry
is left pending by an interruption of the first list.

If the needed child is full, the code goes directly to that
handler. Ancestors are left with their actual partial lists.
A frame waiting for a child has CUR=0 and has not advanced
its STEP for that child. A frame with nonzero CUR already
has its supplying entry and the indicated scanned prefix.
Neither state presupposes a successful next read. In particular
this argument accounts for examinations below a call that
did not return a pair. It is the prefix property corresponding
to [`fillP` and `nextP`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29SrSpec.lean#L174-L212).

### 4.2 Completing and filtering

In [the second pass](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L746-L852)
the start is the last frame in x28, with x7=1.
Finishing a nonroot frame subtracts 64 from x4. Consequently
at every join both children have finished, even though
visits within disjoint branches can be interleaved by heap
depth. For each completed child distinguish

* the first list, ending at COMPLETE,
* the full list, ending at END, and
* the array of usable pointers from OUT to USED.

For the first list use the same `have` and `partner` code
as above with one change. With CUR=0, `batch_draw` stops
at the sum of the two first-list lengths. Compute it by
adding the byte lengths and shifting right by five.
For a resumed or new scan `have` tests x20 against the
supplier's COMPLETE before loading its label and clamps
x22 down to the partner's COMPLETE. If a length is shorter
than the proposed index, this either skips that supplier
or shortens the scan. Even for a highly unequal pair of
lengths the proposed address, computed before testing, fits
in 64 bits. Indeed the lengths are bounded by the two caps,
both below 11000. Comparisons before the loads suffice.
An old nonzero CUR is still valid, since completion retained
both earlier prefixes. All stored continuations therefore
refer to the same entries as before. Record the current END
at COMPLETE on finishing, with at most c entries. This part
of the argument needs no claim that the two first lists
have equal lengths or that all matching pairs are visited.

For a tip, finish appending the remaining nonces or owner
entries, copy the pointers to OUT in order and filter by
(1). For a join, switch to x7=2 and enumerate the usable
children in order, left outermost. Check the two LABEL words
for equality. At a nonroot site the code handles a match as follows.

1. Search only START through COMPLETE exclusive for the
   first record with precisely these L and R **pointers**.
   On success put that record's address on the output list.
2. Otherwise append using the matched children. The new
   address in x8 is the former END. The common `saved` block
   advances END and branches to `use`, which puts this address
   on the output list.
3. The [STOP test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L778-L845)
   comes **after** the pointer write. The invariant at
   `right_out` is `USED=OUT+4t`. Initially t=0 and c is
   positive.
   A nonmatch or a move to the next left child preserves
   `t<c`. A reuse takes `old_pair` directly to `use`
   without HASH. A miss takes `matched`, issues the
   request, appends at END and increments END by 32
   **before** `saved` transfers to `use` with x7=2.
   In both cases `use` writes the pointer, increases
   USED by four, then loads `STOP=OUT+4c`. Only
   `t+1<c` can continue the scan. In HT3 the pointer
   sequence starts at `5d60`. On equality the BLTU at
   `5d74` falls through to the unconditional jump at
   `5d78`, reaching `filter` at `5d84` without another
   request. At most c extra
   appends fit below OUT, including the last candidate.
   No issued match is lost at the limit.

For either branch each output pointer refers to a record
computed on these very children. Even if more than one
occurrence could have been reused, the test is on its two
links, and (1) is tested only after all additions. The
`lone` loop compacts the output in place, keeping exactly
pointers whose TWIN is zero. Its write cursor never passes
the read cursor. This includes the case of an empty output
list. No test is restricted to the candidate subset when
deciding (1). See also [the list forms](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29SrSpec.lean#L215-L261).

Induction up the heap now gives for **every** usable pointer
a unique entry with this value at this site and, recursively,
usable children with the same property. Reuse from the
first list is covered by the same step. A parent will not
subsequently extend the finished list of a child.

## 5. Selecting at the root

In phase zero the root goes from a match straight to
[`_offer`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L853-L904).
With no callback, any previous duplicate sends it to the
second pass, and otherwise it selects. With a callback,
even its accepting return must pass x26=0 for selection in
this phase. A duplicate on this accepting return causes
a miss. With a callback a duplicate also causes a miss
if [a nonroot frame fills](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L752-L760)
in phase zero. So in
every phase-zero success, (1) guarantees uniqueness on every
list and all descendants are present by §4.1.

At the root of phase two, [`combine`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L778-L808)
uses the two already filtered children. HT3 immediately
selects a match. For the other roots the STEP=s check skips
a matching pair just when its left and right indices are
below `(s+1)/2` and `s/2`, respectively. Indeed the two
addresses used in the test are START plus 32 times those
bounds. For these callback trees it is a nonroot frame
that reaches `full` in phase zero. Every ancestor waiting
for a child then has CUR=0 by §4.1. In particular the
root has finished its previous partner scan and has
received no new entry for STEP=s. The two bounds therefore
count the previously obtained root inputs. The root
keeps this STEP while the children finish. Their last
[filter return](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L845-L850)
goes directly to `combine` at the root. Every pair in
the rectangle was compared at the later of its two reads.
A pair outside it uses at least one entry first supplied
after the switch. This gives the
index test of [`newI`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29SrSpec.lean#L304-L316).
A returned pair consists of usable children, so §4.2 applies.
No append to the zero-cap root is needed in either phase.

The callback counter is tested and decremented before each
call. A zero return can continue only with offers remaining.
The root resumes its saved cursor in phase zero or the next
right pointer in phase two. A return of four propagates
out. A return of one selects or ends the search in a miss.
No later offer follows it in either case. The saved x17,x18
survive the call, and the final `selected` reloads x12,x13
and x15,x16 from these same pointers and sets x10=1.
This proves the first-accept assertion on the entire
successful history even across the change of phase.

The two root pointers meet the conditions of §1, and
recursively each selected internal site contributes one
pointer in each of two disjoint child subtrees. Each
nonroot site occurs exactly once in this selected tree.
Together with §3 this proves the claimed link and value
properties. In particular the result is strong enough for
the copy at HT3 and the pointer convention of Signer slots,
including at the first two levels of the owner search.
For HT3 a miss that supplies zeroes on the key side is outside
this success statement.

## 6. Repeats and identification on the examined part

The trace used here ends at the actual successful return.
For replay fix the same routines and control inputs, leaf
triples, menu responses with their links and effective
callback data. Allow changes in unrelated memory, with
initialized entries and frames as proved above. Give the
same replies to all requests of this trace. The proof of
replay is induction on the executed instructions, keeping
agreement on live registers and memory. A new read sees
the same initial data or a value from the corresponding
previous write. Comparison flags, reused pointers and
stopping tests are therefore identical. In particular
COMPLETE and TWIN are set before being read. Unwritten parts
of the reserved slices need no hypothesis. For a supplied
subroutine use the same argument there or explicitly assume
equal effective responses and frames. If those calls
are compared only by their external returns, this proves
replay of selection, with no conclusion about their internal
trace. The same qualification applies to elapsed time.
On an actual run the comparison requires that neither
invocation be interrupted before its successful return.

In particular, on a fixed table one can replace entries
of the table that are not queried by the whole trace,
including the subroutines, while preserving the trace.
If ordering matters, use the actual chronology, with a
query recorded at its call even on a repeat. An assertion
about independent untouched entries under a **conditioned**
table law would require a separate check of that conditioning.

For a matching-site application fix one successful invocation
or such replays. Consider an actual verifier call identified
by site and type, with the same retained answer rule. Suppose
it has the selected output and its request belongs to the
set of requests that completed entries at this site. Use
the same answer on that request as in the examined history.
Then §1 implies that a generating entry for this occurrence
must be the selected one.

* At a join this identifies the ordered request of §3.1,
  hence both child labels. For the concrete owner menu,
  §3.1 pairs each completed tip entry with exactly one
  final root request. This identifies the request and
  its ordered labels by Ring and owner trace §3.1. For a
  replacement menu this step requires the same correspondence.
* At a single HT tip it identifies the nonce and the last
  three column endpoints. At a double tip this argument
  applies to the **second** request. Its header and body
  identify the nonce and the full first answer. If the
  first request was also examined at that fixed leaf
  then the nonce fixes the first request, since the
  leaf source is fixed and its nonces increase by one per
  append. A different first request with that same first
  answer calls for a separate event even when the second
  request is identical.

This discharges the examined part of the sufficient rule
in Ring and owner trace §3.3 and the analogous upper step.
It does not require that every request with the right
syntactic header was examined. Nor does it imply that a
particular selected label was already public at another
call's first use. For calls with changed ticket data, show
that the relevant menu values, endpoint triples, targets,
and offer decisions agree before invoking replay. The
first-accept result uses the actual callback. To use
[Upper cuts](Uniform2754WorkerThreeUpperCuts.md) §5 one must
still identify its result with the prescribed screened judge.

## 7. Checks and limits

From `docs/reduction` use Python 3.11 or later with assertions
enabled. The first command checks the arithmetic, the second
also executes instruction intervals on synthetic inputs.

```sh
python3 -IB scripts/Uniform2754WorkerThreeSelection.py
git show a37ff80d8f24f108da3adcf070232593c1848c4c:src/SignImage2752.lean |
  python3 -IB scripts/Uniform2754WorkerThreeSelection.py --image
```

[The check](scripts/Uniform2754WorkerThreeSelection.py)
uses [the local instruction reader](scripts/Uniform2754WorkerThreeSignerSlots.py)
and the pinned image digests. The optional run checks
all seven frame arrays, including heap indices, headers,
address limits and child and parent links. It checks the
modulus premises of §3.2 at each site. For STEP from 1
through 4 it tests root dispatch with zero and nonzero
CUR at each of the seven roots. These 56 synthetic cases
stop before reading a child value. It then uses
a synthetic table on which matching residues are zero.
For HT it starts with supplied triples. For owner it uses
zero row-two labels, fixed requested degrees and empty
menus. At the offer boundary it supplies an immediate
accepting return. In these seven first-pair walks the
11,946 one-block occurrences before the offer or HT3
return agree in order with direct recursion. They include
exactly one final owner root request at each of the
16+32+64 owner tips in the three walks, checked by tag
and word 1. In these cold menus the check observes one
call at `6fbc`, six at `70a4` and 42 at `7110` per
owner. It checks the ports and fixed words on each
occurrence. It also checks the instructions of HT3 Seek
and `use`, the owner port setup, the two miss stores,
all three menu call sites and the chain packet store
offsets. The four inherited pieces are compared to their
copies in the signer row loop checked against the old
words in [Ring and owner trace §5](Uniform2754WorkerThreeRingTrace.md#5-reproduction-and-scope).
No global claim about traversal order on other inputs is needed.

A second local test takes the HT3 join at heap index 256
with two five-entry tips. For each of the 14 possible
lengths from 0 to 13 of the parent's lazy prefix, it
continues the two children in reverse order and then
the parent. Compare with a separately built alternating
list followed by lexicographic usable pairs. In each of two
duplicate tests there are 13 first-list entries, six reuses
and seven extra appends.
At entry to `filter` (PC `5d84`) all 13 candidates are
present in order, USED=STOP, with 10 tip and 20 parent
requests. The check compares both child pointers, the full
packet and the destination END at every parent request.
The two remaining matching pairs would require new requests.
Neither is issued. Eight pointers survive filtering.

Number entries from zero. Entry 12 uses discarded left
child 0 and is absent from the candidates. Its own flag
is still zero just before the request for entry 14. In one
run entry 14 repeats that singleton. Both flags are one
before the request for entry 15.
In the other run it repeats the value of entries 0 and 1,
already twins. Both runs also check a duplicate of reused
entry 11 and an equal pair among the later appends.

A third test with distinct values takes the other route to
STOP. Pointer 13 reuses entry 8. The next match would need
a new request. For all 14 prefixes the check finds ten
reuses, three appends, 16 parent requests in total and all
13 pointers retained. Each test stops just after filtering
this subtree. It need not predict which prefix length a
whole invocation will reach.

These tests do not access a key or any external hash
service. They supply no new Lean proof, no search success
probability and no signer cost bound.
