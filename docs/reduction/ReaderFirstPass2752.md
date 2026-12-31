# The first pass on an arbitrary replacement block at 2,752 bytes

## 1. Claim

Fix the normalized rows of [ReaderAssembly §2](ReaderAssembly2752.md).
At **every** old table, address and replacement block v, suppose the
first list is nonshort and the scan with the prescribed carry, offer
count and fourteen refusals has exhausted = false. Then

* at an upper address the input and v are absent from zeros,
* at an owner the isolated zero-base call on the installed normalized
  block has a finite first exit with return one.

These are the two issue fields of [MaskFirstFacts](../../src/Uniform2752MaskFirstFacts.lean).
This paper proof supplies the local instruction implications used by
[LocalRows](Uniform2754WorkerThreeLocalRows.md). It uses its deterministic
list construction and the existing packet, count and menu arguments
at the points specified below. It does not assert that a signing run
with arbitrary inputs and a global timeout finishes. The loss bound
for short lists is separate.

Use the [loaded signer](../../src/SignImage2752.lean) on main at
`1d3ae8d0b`. The following generators specify the instruction blocks
in execution order, with the same local labels at each instantiation.

* [HT](../../generators/ht3_image_2752.py) defines tree, _frames,
  _ports, _read, _tip, _pair and _offer.
* [Owner](../../generators/owner_image_2752.py) substitutes _owner_frames
  and _owner_tip and shares the traversal, pairing and caller.
* [Signer](../../generators/sign_image_2752.py) supplies attached,
  owners, the menu and the offer callback. The callback is distinct
  from the tree caller _offer.

### Inputs to the local calculation

For an upper zero witness take its actual invocation. In particular
there is a fixed table, enough steps for the completed return, a
valid target carry and the endpoint triples at the address. By
[UpperInputs §§1–3](Uniform2754WorkerThreeUpperInputs.md) and
[UpperLaw §3](Uniform2754WorkerThreeUpperLaw.md) these are the
inputs used to form its e. The named mark stores leave the input
triples unchanged. A return of zero need not yield a selected path.

For the owner take [Rebase §4](Uniform2754WorkerThreeRebase.md)
literally. Start at the supplied address p, with its carry, valid
fixed cuts, clean cache, zero-base endpoints and the prescribed
normalized answers. Give every finite prefix enough steps.
All queries used by that calculation are in the enlarged block.
Any map on it extends to a one-block reply function by arbitrary
values on the complement. The stores proving cache validity below
use the shape and bounds of the entries. They never require a
particular distribution of the replies.

In both cases use the count banks of UpperInputs §4 and the calling
conventions of [Selection §2](Uniform2754WorkerThreeSelection.md).
The cost of initializing these inputs is outside this first-list
claim. The part of Selection used here is the layout and individual
instruction effects, independent of its selected-pointer conclusion.

## 2. Initialization

The attached loop clears PAD before each tree. The owners entry
does so before dispatch by height. At x2 = 0x18d0 the carry and
PAD occupy offsets 32 and 40. The caller saves its link and tree
number or p in control words 0 and 8. The 32-bit offer counter at
offset 16 is initialized as follows.

| Tree | Judge layer | Offers | First PC of seek | End of allocated lists |
|---|---:|---:|---:|---:|
| HT2 | 3 | 1328199 | 0x4f2c | 0x7b0840 |
| HT1 | 2 | 1090041 | 0x4428 | 0x7b8880 |
| HT0 | 1 | 898520 | 0x3954 | 0x74d0f0 |
| Owner 16 | 0 | 722181 | 0x7798 | 0x44e850 |
| Owner 32 | 0 | 722181 | 0x7f7c | 0x468f50 |
| Owner 64 | 0 | 722181 | 0x87e0 | 0x4e7850 |

For heap index i starting at one, x4 advances by 64 from base+64.
The bases 0x92000 and 0x101000 are multiples of 128. The parent
is base+64⌊i/2⌋ and LEFT is base+128i at a join, zero at a tip.
Consequently XOR with 64 exchanges the two child frame addresses.
Each nonroot frame has one parent.

At a site of capacity c, if the running address is A then both
START and END get A, LIMIT gets A+32c, and two more reservations
of 32c and 8c advance the address to A+72c. This gives the table
from initial addresses 0xc0000 and 0x104000. The root reserves
zero slots. The doubleword zero store at offset 24 clears STEP
and CUR. HT selects the first exclusive bound above i in ROWS,
using its modulus and, away from the root, capacity. The owner
loop at depth d uses the previous profile row for capacity and
the current row for modulus, with zero modulus at a tip. The
depth counter in HT changes at the next power of two. Substitution
gives exactly the headers and tip ordering of Selection §3.1,
including the two leaf depths of HT1. These loops run through
index 2n−1 for n tips. They finish at the root with x7=x26=0
and x27=131. The port setup writes the tree number or p to
8200 with request at 8192, length 64 and reply at 8256.

## 3. A request for one more output

At seek the root branches straight to join. At every other site
the unsigned comparison against LIMIT occurs before dispatch.
On the first pass, at STEP=2j+b the low bit gives the offset
64b from LEFT for the supplying frame. Flipping that offset's
bit 6 gives the partner. With CUR zero and x7 zero, control goes
to the supplying child. The parent frame retains STEP and CUR.
On resume the parent is recovered from offset 20 of that child,
the sibling by XOR, and x16 from the sibling START. With nonzero
CUR the branch to have instead keeps x16 equal to CUR.

At have, x20 becomes supplier START + 32j. Register x22 receives
partner START + 32(j+b). This follows from shifting STEP right
one before scaling and adding 32b only at the partner. The scan
compares x16 with x22 before reading the partner label. Each
read advances x16 by 32. On equality the advanced pointer goes
to CUR, including when equal to x22. The two pointers in x17
and x18 are x20 and x16−32 in that order for b=0 and reversed
for b=1. Exhaustion increments STEP and clears CUR.

To see these addresses are live, start a fresh step with child
counts (j+b,j), true initially. The requested child has count j
and returns one further value. The other count is j+b. Until
the scan ends neither count changes, even across a callback or
a return to this site's parent. On exhaustion the new counts
are exactly those for the next step. Hence the pairs are the
successive edges of growing squares in LocalRows §2. Each read
is within a produced prefix. Supply up to the nonshort list length
follows by induction on height as in LocalRows §4. The inner scan
is finite and increasing. Each new step requests a new child
output. No transfer to full or batch is needed through the
prescribed prefix. Counts never exceed the two child capacities
combined, well within the 32-bit STEP field.

## 4. Entry values and flags

At an HT tip the index is (END−START)/32. The three endpoint
pairs go at packet offsets 16,32,48. Their extra bits are placed
at 40,41,42 in the header, above the nonce starting at bit 33.
At HT1 and HT2 the shifts clear the high 24 header bits, the two
additions add 2048 and the entire first reply replaces offsets
16 through 47 with zeros in the final 16 bytes. This supplies
the second request. At a nonroot match the join copies the header,
two ordered values and two zero words. Word one remains the tree
number. Thus the requested packets agree with LocalRows §2 on
every table, including when replies coincide.

At an owner tip use the current owner number and the byte offset
END−START for the menu. Apply [LowerInputs §3](Uniform2754WorkerThreeLowerInputs.md)
in the following order. Initially each cache has no live flags.
For the indicated pair enumeration, each missing half needs its
two quarter endpoints. A missing quarter starts from the supplied
pair of row-two values, both zero here. For each missing record
the call at degree seven is followed by the seven unary calls,
clearing the nonce before testing the cut. The capture changes
only the saved mark. Only after the endpoint is stored is the
record live. The same argument gives the half from its quarter
endpoints. A hit uses the stored endpoint, which agrees with a
fresh evaluation by determinism. Different owners have disjoint
8192-byte cache regions. The induction therefore holds under
arbitrary interleaving and every requested menu value and link
agrees with the first list. It uses bounded loops and no claim
about reachability from a sign. The menu restores its saves in
[x2+88,x2+176), keeps x26 and restores the word at 8200. The tip
uses the low byte of the returned value for the modulus 256.

For the shared reduce code let E be 119 for a double tip, 120
otherwise. With x19=E−64 the two shifts keep the low E−64 bits
of the second word. The next word modulo 131 supplies the high
residue. For parent modulus m the matching label is

    ((2^64 mod m) · (word₁ mod 2^(E−64)) + (word₀ mod m)) mod m.

The multiplication and addition fit since the first factor is
zero for power-of-two moduli and otherwise the sum is at most
130·(2^56−1)+130. This is the low-part label of Selection §3.2.
The stored two-word value also contains the high residue.
The twin scan tests both words against earlier entries from START
to END, setting x26 and both flags on the first equality. On the
nonshort prefix the earlier values at this site are all distinct
from the new one by LocalRows §2. Thus x26 stays zero. The owner
tip has the same two-word test. Each append advances END by 32
and, in phase zero, returns to resume. The entry writes, flag
updates and cache writes spare the suspended parent cursors by
the disjoint intervals of §2.

## 5. Returning from the judge

At a root match _offer first tests the offer counter, decrements
it once and saves x4, x6, x7, x17, x18 and x26 through x31
in the eleven consecutive words starting at control+24. The
pair at the two saved pointers is passed in x12,x13 and x15,x16.
For judge layer l the packet is

    4 + l·2^8 + leaf_l·2^12 + ⌊p/2^shift_l⌋·2^64
      + left·2^128 + right·2^256,

with shifts 9,19,28,37. Thus fixing the address fixes the
relevant leaf and parent even for witnesses differing in lower
fields. At the owner this uses the actual p. By UpperInputs §5
the quotient correction, carry comparison, digit unranking and
screen implement [judgeAll](../../src/Uniform2752Judge.lean).
They use the fixed count banks and only the current draw for the
decision. The bounded divide and half routines return to the
saved continuation. The callback writes the draw packet, reply,
digits and refusal count, disjoint from the saved caller words,
active entries and frames. In particular it leaves the previously
advanced CUR intact.

A cutoff or carry miss returns zero without changing PAD. On
a refusal the incremented PAD gives four on reaching fourteen
and zero below it. Acceptance gives one. The caller reloads its
control base, restores all eleven words and tests four first,
then nonzero, then remaining offers. On a continuing zero it
restores the ports and goes to seek. A one with x7=x26=0 goes to
selected, including on the last offer. This path reloads the
ordered pair, sets x10=1 and returns via the original link.
There is no need to infer anything about a later sign from this
local return.

Apply the [exhausted](../../src/HonestRetryTape.lean) recursion
to the remaining offers and 14−PAD. A false value requires both
counters positive. On skip or retry it requires a false value on
the tail with the updated counters, so continued execution cannot
take the depleted-count or refusal-stop exit. The preceding cursor
proof supplies the next required draw, in order. Induction on the
offer count ends at a one. This argument also supplies a finite
return in the isolated owner convention.

## 6. Quantifiers and replay

For an arbitrary old argument and replacement v, the upper input
is unchanged by replacement since its higher set misses this
block. A disabled tag belongs to no zero witness. Otherwise,
if the pair (e,v) belonged to zeros, take any one witnessing
invocation. Its fixed data, current block and carry give exactly
the same list, ordered judge replies and scan. Sections 2–5
force that invocation to return one, contradicting its completed
zero. No invocation of the arbitrary argument itself is needed.
For the owner take the restriction after installation, which
equals v at every block coordinate by the placement identity.
Its carry is unchanged for the same disjointness reason. Run
the isolated calculation directly. This proves both assertions
of §1, including cases with no paid visit at the address.

Run from the repository root with assertions enabled.

```sh
python3 -B generators/sign_image_2752.py --check
python3 -IB docs/reduction/scripts/ReaderFirstPass2752.py
python3 -B docs/reduction/scripts/Uniform2754WorkerThreeSelection.py --image < src/SignImage2752.lean
python3 -B docs/reduction/scripts/Uniform2754WorkerThreeUpperInputs.py --image < src/SignImage2752.lean
python3 -B docs/reduction/scripts/Uniform2754WorkerThreeLowerInputs.py --image < src/SignImage2752.lean
```

The generator checks the 7,964 instructions and 40,960 data bytes
against the module and its manifest. The [additional test](scripts/ReaderFirstPass2752.py)
uses the existing instruction interpreter. It exercises both
supplier sides in all six routines on synthetic lists with an
already live cursor, through the actual callback and caller.
It checks the request pair order, cursor, controls, unchanged
entries and the exits on six sequences, including last-offer
acceptance and the fourteenth refusal. These 72 local tests do
not enumerate reachable executions or constitute a Lean proof.
