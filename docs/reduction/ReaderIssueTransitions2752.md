# R3 installed transitions for the six first-pass rows

Use [ReaderIssuePaused2752](ReaderIssuePaused2752.md) for the logical
boundary, references and suffix induction. The following is the
instruction argument on the 8006-word image with instruction digest
eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3.
It can be read from SignLogCode2752 or assembled from the earlier
955d7e95 image by Uniform2754WorkerThreeLogCap2752.propose. The two
images have the same length. Size and entry addresses do not
identify the installed jumps.

## 1. Cut points and projections

All entries in the table are hexadecimal byte addresses. P is the
ordinary partner loop, T the ordinary twin loop. Q is the callback
entry. F is the local instruction setting x10 to zero. C is the
saved caller link. Keep C as a first-return cut throughout.

| row | seek | P | T | Q | F | C |
|---|---|---|---|---|---|---|
| HT0 | 3954 | 39f0 | 3b8c | 2648 | 3dfc | 1f74 |
| HT1 | 4428 | 44c4 | 46a0 | 2c10 | 4910 | 1e10 |
| HT2 | 4f2c | 4fc8 | 51a4 | 316c | 5414 | 1c88 |
| owner 4 | 7798 | 7834 | 79ac | 20ec | 7c1c | 7190 |
| owner 5 | 7f7c | 8018 | 8190 | 20ec | 83a0 | 7248 |
| owner 6 | 87e0 | 887c | 89f4 | 20ec | 8c64 | 7300 |

Below, bare offsets from P,T,F are decimal bytes. Check the four
changed instructions in each row by fetch. The first three are
JAL x1 to the indicated helper, with return address four bytes
past the call. The last is a jump without link.

| site | destination | purpose |
|---|---|---|
| P−172 | 0x3be8 | clear the head arrays |
| P−4 | 0x3c18 | ordinary or indexed scan |
| T−4 | 0x3c54 | ordinary or indexed insertion |
| T+68 | F | Full exits locally |

Use word indices relative to seek = P−156 for the shared read
block. Frame j is at base + 64j, with base 0x92000 for HT and
0x101000 for owner. Use control 0xb2000 and 0x100000 respectively.
Offsets 0,4,8,12,16,20,24,28 of a frame hold START, END, LIMIT,
MOD, LEFT, PARENT, STEP, CUR as unsigned 32-bit fields. Keep the
installed static descriptors and the slot and head separation of
the layout proof. At a seek retain x2=0x18d0, x3=control, x4 the
current frame, x6 the root frame, x7=x26=0, x27=131, the saved
caller at control, tree or position at control+8 and 8200, and
ports x5=0, (x10,x11,x12)=(8192,64,8256).

For each local path prove the fetch and register equations, the
changed memory cells below and equality off their aligned words.
A 32-bit store also preserves the neighboring 32-bit field of
the same word. Preserve the waiting frames, parked scan cursors,
count banks, input words and saved links by disjointness. Chain
the paths with their own lengths. Until the final JALR no source
PC may equal C. The shared helper and tree windows are above all
HT caller links. For owner, the tree windows start at 0x74c0,
the menu ends before 0x7164 and the shared helper, callback and
its arithmetic routines are below 0x7190. Check callback and
arithmetic source windows separately for HT as well.

## 2. Installation, seek and scan

1. At P−172 descriptors are installed. The helper sets x26=0,
   reads the left descriptor from x6+16 and the two limits from
   offsets 8 and 72 of that descriptor. With x13=64 it stores
   two zero doublewords and advances both pointers by eight per
   iteration. After i iterations exactly the first 8i bytes in
   each 512-byte array have been cleared by this loop, independently
   of their previous contents. Return at P−168 and finish the
   ordinary entry suffix. This gives Idle(0) with empty chains.
2. At seek word 0 the root bypasses the END test. Words 1–5
   compare the unsigned END and LIMIT before testing LEFT. On a
   nonroot demand the strict room inequality excludes Full.
   LEFT=0 goes to word 65. Otherwise at words 6–14 load STEP in
   x13, parity b in x14, supplier LEFT+64b in x9 and partner
   LEFT+64(1−b) in x8. A nonzero CUR in x16 goes to word 24.
   Otherwise x7=0 selects the descent at 16–17 setting x4=x9.
3. A committed child takes word 18 with x4 still its descriptor.
   Set x9=x4, load the parent into x4, reload its STEP and parity,
   and XOR the child address with 64 for its sibling. Indeed
   LEFT is a multiple of 128. Load partner START into x16.
   At word 24, shared with resumption, compute x20=supplier
   START+32j and x22=partner START+32(j+b). Word 32 skips the
   batch tests since x7=0. Call scan at word 38.
4. Scan always loads the tag from x20+24 into x21. Below root
   return at P with x16 unchanged. There compare x16 against
   x22 before reading. The unequal edge advances x16 by 32 and
   loops. Induction on the remaining slots gives firstHit.
   A match stores the advanced x16 in CUR and reaches P+20.
   Exhaustion goes to P+48, even on equality at the first test.
5. At root read CUR into x23. If zero, instead form the address
   partner LIMIT + 4·tag in x23. Load its unsigned word to x16.
   Zero means jump via x1+48 to P+48. Otherwise store x16+28 in
   CUR and add 32 to x16, then jump via x1+20 to P+20. Thus both
   match paths have x20 and x16−32 as supplier and partner.
   P+20 puts them in x17,x18 in that order for b=0 and reversed
   for b=1. On exhaustion P+48 stores STEP+1 and zero CUR and
   jumps to seek. These jumps explain why the last saved link
   cell, even one containing zero, cannot be replaced by CUR=0.

## 3. Output and insertion

At an HT tip x17=(END−START) shifted right five is the nonce.
Shift it left 33 into the descriptor header. Copy the low two
words of each input triple to 16,32,48 and merge its last word
shifted by 40,41,42 respectively into the header. HASH uses
the preserved tree word. For HT1 and HT2 keep the low 40 header
bits, add 1024 twice, copy the four answer words to 16 through
47 and zero 48 through 63 before the second HASH. Set x18=0
and x19 to 55 for double tips, 56 for single tips.

At matched, x4=x6 goes to the offer block. Otherwise copy the
descriptor header and the ordered two-word operands from x17
and x18 to packet offsets 16 and 32, zero the final two words,
HASH and use x19=56. In both HT tip and pair reduction write
x13=reply word zero and x15=the low x19 bits of word one OR
((word two mod 131) shifted left x19). At x8=END write these
two words and x17,x18 at offsets 16,20 as 32-bit fields.
With m the parent modulus, reducing the unsigned all-ones word,
adding one and reducing again gives 2^64 mod m. Multiply by the
masked second limb, add x13 mod m and reduce. Use the no-wrap
bound of ReaderFirstPass §4. Store that label at +24 and zero
at +28. At T−4 x16 still holds the label.

Owner tips have a private append loop. At word 65 load x8=END,
x9=START, x13=END−START in bytes and x14=owner index. Call the
menu at 0x6da8. Use the cache induction of ReaderIssuePaused §3
at the quarter and half calls 0x70a4 and 0x7110 and the root
HASH at 0x6fbc. Keep the stored half pointers and the returned
x15,x16 value. Use x15 AND 255 for the label and store a zero
flag. Compare both words at each earlier slot beginning at x9.
No equality is possible. At x9=x8 increment END by 32 and return
to word 18 since x7=0. Owner internal joins use the shared pair
path above.

At T−4 the append helper reads PARENT. Below depth one it reloads
START into x16 and returns to T. Each earlier full value differs,
so one of the two unequal branches reaches the 32-byte advance.
At x16=x8 go to T+44 with x26 unchanged. At depth one initialize
x18=LIMIT+4·label, x17=256, x16=load32(x18). After i unequal
records x18 names the incoming cell of the remaining suffix,
x16 its contents and x17=256−i. An unequal step decrements x17,
tests for zero and moves x18 to the current slot+28. The reference
bound gives at most 255 such steps. Equality would require both
x13 and x15 equal and is excluded by the reference distinctness.
At a null pointer store x8 at x18 and return via x1+44. No slot
other than the predecessor link and the prepared record changes.
T+44 commits END=x8+32, then x7=0 branches to word 18. This
returns a single record even when its new END equals LIMIT.

## 4. Offer and return

At T+404 test the 32-bit counter at control+16, subtract one and
store it. Save registers in the order of ReaderIssuePaused §4.
Load the two operand pairs via x17,x18 and call Q. At Q the
packet at 0x4000 contains the fixed digit shifted left 12 OR
(4 + 256ℓ), the position shifted right by 9,19,28,37 according
to ℓ, the four supplied limbs and two zero words. The HASH
destination is 0x4040. For x the low 144 bits of the reply use
Uniform2752DrawDiv.divide_eq. The estimate from the high 64
bits of x leaves residual below twice the divisor. Compare the
two residual limbs high first and low on equality. Subtract the
divisor once with borrow and increment the quotient exactly when
the residual is at least the divisor. Thus x6 is the quotient
and the two limbs the rank. A quotient at least K_HIT_144 times
the carry count, or a wrong remainder modulo that count, exits
with zero and no PAD store.

On the gate save the link in x31. Use UpperInputs §§4–5 for the
two bank pointers, the sum split and the two half calls. The
first half has length 11 and HT3's judge uses its narrow initial
count before removing the 4096 displacement. Use the ordered
suffix-count induction of ReaderIssuePaused §4. Restore x1 from
x31. Count the digits below WIDTH−1, adjusting digit zero by
one at judge layer 3. Reject if this count is below LENGTH−2.
For each of the last nine digits the unrolled loop ORs a bit
for exactly those scheduled visits j with digit ≥ j+1. By induction
over the nine groups x14 is the union of visited bits. Require
the full mask of 6+(ℓ mod 2)+3 bits. These two tests are the
screen of UpperInputs. On rejection increment PAD and return zero
below 14 or four at 14. On acceptance return one.

Reload control and all eleven saved words. At F−84 subtract four
into x9 and at F−80 take the changed BEQ to F on equality.
Otherwise nonzero takes acceptance before the counter test.
A continuing zero with positive remaining offers restores the
ports, including the saved tree or position at 8200, and jumps
to seek with x7=0. On acceptance x7=x26=0 leads to reloading
both ordered values and setting x10=1. Skip F and use F+4 and
F+8 to load the original link and jump to C. In contrast F sets
x10=0 and uses the same two instructions. The false-exhausted
induction excludes every route to F on the required prefix.

## 5. Reproduction and limits

Run [ReaderIssueTransitions2752.py](scripts/ReaderIssueTransitions2752.py)
from the checkout with assertions enabled.

    python3 -IB tools/replay_notes.py ReaderIssueTransitions2752

The replay checks the image digest, count banks and the existing
indexed tests on all six rows, including a deliberately dirty
initialization, ordered pairs, equal values, 256 unequal records
of one tag and refusal of insertion 257. It also runs the first
tree walks against the reference packet sequence. In table order
the numbers of requests up to the callback are
1022, 2974, 1534, 798, 1598, 3198. These walks use a stubbed
accepting callback and a sentinel link.

Separately it runs the actual callbacks on synthetic suspended
rows with the real caller links. Each of the six rows and both
supplier parities has seven cases. The previous partner is slot
zero. Its saved cursor is slot zero plus 28. The supplier has
j+1 records and the opposite prefix has j+b. Check each packet,
ordered pointers, preserved records and controls, PAD, counter,
STEP, CUR and the next seek or return. The cases cover last-offer
acceptance, last skip, refusal fourteen, refusal then acceptance,
skip then acceptance, two refusals ending at fourteen and two
skips followed by exhaustion of the current chain with one offer
still available. The last case tests the nonzero saved cell whose
contents are zero and the subsequent STEP advance. All 84 cases
passed. These are local regression checks. They do not enumerate
possible heaps, prove the symbolic invariants in Lean or require
a signing key.

The replay also exercises both supplier parities at descriptor
four in every row. Starting just past an earlier partner it skips
a different tag, commits the last matching pair, returns at seek
word 18, then resumes at the one-past cursor. All twelve cases
advanced STEP with no further partner read required. These local
fixtures specify the live operands for this transition only.

For each owner width it starts one dirty menu at the last owner,
runs the installed clear and evaluates all 616, 274 or 211 tickets
with zero row-two inputs and capture degrees 3 and 4. Supply the
position at **both** 4320 and 8200. The menu reads the former when
forming its chain header and restores the latter. The replay
checks each ordered query and returned endpoint, both child links
and all final live flags, stored triples and cache links. The
resulting call totals were 1176, 690 and 579 respectively.
