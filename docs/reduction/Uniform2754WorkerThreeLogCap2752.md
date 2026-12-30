# A bounded 2,752-byte log signer at the same PCs

**Paper proposal.** Change 80 of the 8,006 instruction words in the
[log image](Uniform2754WorkerThreeLogTail2752.md#1-which-run-and-which-exits).
Keep the payload, all entry PCs, key generation, verification and
signature format. The proposed sign image still occupies 72,984 bytes.

| Question | Bound |
|---|---:|
| Whole signing run, any table and input | 67,017,582,400 cycles |
| Margin below 2^36 | 1,701,894,336 cycles |
| All scan and payment stops together on a good key, joint probability | < 0.041152 × 2^−395 |
| Sign compression moment under the physical stage prices | ≤ 65505.498629 |

The cycle calculation uses deterministic local machine invariants.
The probability calculation additionally uses the stopped-prefix
and digest laws of the [tail check](Uniform2754WorkerThreeLogTail2752.md).
The [companion](scripts/Uniform2754WorkerThreeLogCap2752.py) assembles
the candidate in memory. It supplies test vectors and arithmetic,
leaving installation and the corresponding machine proofs open.

## 1. What changes

A counter of offers alone cannot price a long scan with few matching
labels. Two quadratic loops at the root dominate the time on long
first lists. A single index serves both. Give each of the root's
two children an array of heads, one per residue. Keep the entries
of each bucket linked in order of emission. Only a value with the
same label can be a full-value twin. When the root asks for partners,
the matching bucket is exactly the subsequence the original scan
would keep.

Use this index on the six paid trees, with just one of the three
owner widths reached per visit. Keep the old loops below these
children. Leave the callback-free HT3 alone, including its second
pass. On a paid tree do the following.

1. Return a local miss on first full. No paid second list is built.
   Take the same exit on finding a full twin at a root child or on
   trying to insert a 257th entry into one bucket. Keep the deeper
   x26 veto. Keep the offer counts and the fourteen-refusal rule.
2. After j failed payments allow scan indices below
   nⱼ = 2^25 − j·2^21. Test the **absolute** scan index, without
   resetting it. Stop at 15 failed payments. On retry stop also if
   the advanced index has already reached the smaller limit.
3. Preserve the row, pair and exact failure log. These still record
   the first failing stage. The new stage exits depend only on that
   stage's deterministic data and incoming choices. For a fixed
   table, the modified stage procedure has to be used in the visit
   model as well as in the actual machine.

In particular the guard does not change a successful visit into an
unrecorded skip. Compared with the uncapped signer, a lost rescue
or a bucket overflow can change the first issuing salt. Establish
first-present and issue agreement for the new searches themselves.

## 2. RV64 specification

Use little-endian 32-bit instruction words, byte PCs in hex and
decimal immediates in the pseudocode. Start from instruction digest
`955d7e95a00bbb87c045ea7448fe2069c636a1e6f1a8fcae43256b5a23a025b5`.
The proposed digest is
`eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3`.
The companion's `--words` prints all PC, old-word and new-word
triples. Its `helper` function gives the exact assembler statements,
including every branch and destination. The entire helper occupies
54 words in [3bd4,3cac), inside the discarded HT0 batch body.

At 11d8 replace the old limit load with `jal x3,3bd4`. At 1454
load 15 into x7, word `00f00393`. On resume x2 is 18d0, x25 has
the advanced index, and the paid count at x2+8 is below 15. The
word load suffices for this count. The following loads at 11dc
and 11e0 replace the two temporary registers x3 and x4.

    3bd4   lwu  x4,8(x2)
           lui  x26,0x2000
           slli x4,x4,21
           sub  x26,x26,x4
           jalr x0,0(x3)

The gate uses x26 as the limit. The paid tree later resets x26
as its local twin flag. The existing reload on retry separates
these two uses. A final blocked or unselected scan still runs
through the existing unsigned comparison at 1368.

In the following table the first three substitution columns are
`jal x1,3be8`, `jal x1,3c18`, `jal x1,3c54`, respectively. At
Full use `jal x0,Miss`. All six saved tree links are already in
the control frame. Their returns reload x1. The local links in
this table expire before the next callback. These 24 words, the
two counter words and the 54 helper words are the whole change.

| Tree | Init | Scan | Append | Full | Miss |
|---|---|---|---|---|---|
| HT0 | 3944 | 39ec | 3b88 | 3bd0 | 3dfc |
| HT1 | 4418 | 44c0 | 469c | 46e4 | 4910 |
| HT2 | 4f1c | 4fc4 | 51a0 | 51e8 | 5414 |
| Owner 16 | 7788 | 7830 | 79a8 | 79f0 | 7c1c |
| Owner 32 | 7f6c | 8014 | 818c | 81d4 | 8400 |
| Owner 64 | 87d0 | 8878 | 89f0 | 8a38 | 8c64 |

### Memory and register contract

A frame at f has 32-bit START, END, LIMIT, MOD, LEFT, PARENT,
STEP and CUR at offsets 0,4,…,28. x6 is the root frame. Its
children are at LEFT and LEFT+64. Each holds c records of 32
bytes in its first list. From LIMIT to LIMIT+32c the old layout
reserved a second list. Use exactly the first 512 bytes there
as 128 little-endian 32-bit head pointers. Every c exceeds 16.
The two ranges are aligned, disjoint and internal to the old
allocation. These are their starts, read from initialized frames.

| Tree | Left | Right | Number of labels |
|---|---|---|---:|
| HT0 | 11c300 | 1eb9c0 | 124 |
| HT1 | 1086c0 | 1ab5f0 | 78 |
| HT2 | 115d80 | 1d6fe0 | 90 |
| All owners | 163b40 | 23b090 | 128 |

In a root child only, entry+28 holds the next pointer in place of
TWIN. Keep the value at +0,+8, the child links at +16,+20 and
the matching label at +24. Zero is the empty pointer. All live
addresses fit a word. The old consumer reads the operands and
links without consulting +28. The old filter was the consumer
of the per-entry twin flags. It is unreachable in every paid
tree once Full jumps to Miss. x7 stays zero in the search
control, including across saved and restored callbacks.

* **Init at 3be8.** Replace the original x26 reset with that reset
  and a clear of both arrays, even on a retry. Load LEFT through
  x8 then the two limits through x9 and x8. With x13 counting
  down from 64, store two zero doublewords, advance each pointer
  by eight and repeat. Return through x1. x4 and x6 still name
  the root. The following code sets x27 and x28.
* **Scan at 3c18.** Load x21 from x20+24 as before. If x4 differs
  from x6 return to x1. At the root x20 is the supplier, x8 the
  opposite frame. Load x23 from CUR. When zero set x23 to
  LIMIT(x8)+4·x21. Otherwise it already points at the link slot
  following the last matched partner. Load x16 through x23.
  If zero return to x1+48 (advance). Otherwise save x16+28
  through x23 into CUR, add 32 to x16 and return to x1+20.
  This reaches the original orientation test with the same
  postincremented partner pointer. The advance code clears CUR
  and increments STEP. x14 keeps its side bit.
* **Append at 3c54.** The previous stores wrote the matching
  label and zeroed +28. x8 is the pending entry, x13 and x15 its
  limbs and x16 its label. Load PARENT(x4) into x9. If it differs
  from x6 restore x16 from START(x4) and return to x1. Otherwise
  form x18 = LIMIT(x4)+4·x16 using x19 for the scaled index.
  Load x16 through x18 and start x17 at 256. While x16 is nonzero
  compare both limbs via x19, exiting to x1+624 on equality.
  Decrement x17 on an unequal record. Exit to the same miss if it
  reaches zero. Otherwise set x18 to x16+28, load the next x16
  through this slot and repeat. At a null pointer store x8 through
  x18 and return to x1+44 (saved). Only saved advances END.

Induct on completed child insertions. Each chain contains exactly
the prior entries of that label in order. A full twin has the same
matching label, since the low 120 bits agree. A successful insert
therefore extends a chain of at most 255 distinct entries by a
new last entry. During a partner walk the opposite child is frozen,
so the saved link address remains valid until advance. This proves
the old alternating order through the first new exit, without
assuming well-distributed labels. An all-equal label pattern also
obeys the deterministic time bound.

## 3. Deterministic cycle account

Use one cycle for ordinary instructions except the four-cycle
M operations specified in [Riscv](../../src/ShrincsGolf/Riscv.lean).
All the HASH calls below use one block. The cycle price of 130
also covers the instruction. A span priced at one per word plus
three per M operation can therefore conservatively add 130 per
executed HASH. Every partial traversal is bounded by the same
nonnegative charges. This account assumes the stated frame,
pointer, call-return and decoder invariants, including preservation
of the loaded counter and protected ranges. It uses no rarity of
shortages, bad labels or expensive offers.

### Startup, including the second pass

The [segment count](Uniform2754WorkerThreeLogTail2752.md#6-room-for-a-single-segment)
gives C = 59570, P = 59749949 for HT3. Only this tree can still
reach batch. Use 8P for both partner passes, 28P for earlier-value
scans of up to two lists, 14P for old-pair lookup and 8P for the
nested second-list nonmatch scans. The root has no old-offer
skip loop in HT3. In particular these 58P ordinary cycles include
the full earlier-value and pointer scans when completion fails.
The remaining forward pieces number at most 24C+6. Each costs
at most 404 ordinary cycles, the 383 words and seven M operations
in [5808,5e04). At most 2C one-block hashes fill the lists.

For the builder, [5e04,621c) has 262 words and 15 M operations.
A forward traversal costs at most 307 ordinary cycles. There are
35 groups of at most 12 leaves. Per group allow 100000 ordinary
cycles. The PRF loop runs at most 13 times, then at most 25
coefficients use up to 104 limbs each. The latter loop has five
words including the two divisions or remainders. Even 16 cycles
per limb, a full forward span per coefficient and another per
PRF iteration fit. Each leaf has at most 22 chains. Per chain
allow 80 forward spans at 320 ordinary cycles, covering 25
polynomial iterations with the helper, 54 marks and a final
exit. The helper is included once per polynomial iteration,
and its return resumes the same span. Add 1000 per leaf for
setup and endpoint copies. The builder's HASH count is at most
35·13 + 412·22·54.

Another 10 million cycles cover the entry, top copy, two count
tables, narrow row and seed through the first scan, including
an early top rejection. The copy visits 822 heap records at
most once, the two divisions use 64 iterations, and each table
uses 11 rows with at most 446 sums and a loop body of at most
48 cycles. The narrow copy uses fewer than 446 passes. This
also covers the initial limit helper. Thus 350 million cover
the builder and these outside costs together. In all,

    58P + 404(24C+6) + 260C + 350000000
      = 4408578386 < 4500000000.

### One paid body

Allow all four searches to run to their caps, with **every**
prior successful upper search paid again. The old first-list
capacities are unchanged. Over the four reached trees let C be
the sum of the nonroot capacities, H the sum for the eight
immediate root children and P′ the sum of squared child capacities
over one sibling per pair **below** those children. Thus for each
tree subtract the square of its root child capacity from P in the
segment table. Maximize the sums independently over the owner
widths. This gives C ≤ 364428, H = 88616 and P′ ≤ 92471050.
The four offer counts sum to M = 4668240.

| Component | Cycle debit |
|---|---:|
| HT2, HT1 and HT0 leaf builders | 460817120 |
| Ring and row copies | 150000000 |
| Menu calls at the owner tips, at most 13504·9000 | 121536000 |
| Deeper partner and twin scans, 11P′ | 1017181550 |
| Indexed insertion scans, 2560H | 226856960 |
| First-list control and production, 1024C | 373174272 |
| Offers with the ordinary nonhit path, 336M | 1568528640 |
| Hits, fixed control, paths, reveals, pack and exits | 16000000 |
| **Total** | **3934094542** |

The following charges explain the row ceilings.

* **Builders.** Use 124854769 + 211107625 + 124854726 from
  [SignLogLeafBuild](../../src/SignLogLeafBuild2752.lean) and
  [its windows](../../src/SignLogLeafWindow2752.lean). Those
  instruction intervals and the leaf data are unchanged. These
  prices already include the leaf HASH calls.
* **Ring.** In [the row loop](../../generators/sign_image_2752.py)
  for height h the count on row j from 45 down to 2 is
  min(2049,2^(j+h+1)). Each site uses one plus its degree in
  calls. The degree is 35 at 45, otherwise byte j of the table
  at 2^24−712. This gives 780143, 793974 or 807293 calls. The
  outer span [6a8c,6cf8) costs at most 161 ordinary cycles per
  site and each extra unary pass [6c30,6cbc) at most 38.
  Add 130 per call. Another 200000 cover the 46-row forward
  loop, 44 siblings, at most 512 row copies and 8192 flag clears.
* **Menu.** Even disregarding cache hits there are at most two
  sides with three chains per side and a final root hash per tip.
  Each chain has one pair and at most seven unary calls. Charge
  47+7·33+5 ordinary cycles per chain from [7028,7164) and
  8·130 for HASH. Add one traversal of [6da8,7028), one extra
  [6e00,6f60) and 130 for the root. This gives 8337 per tip.
  The maximum tip count is max(16·616,32·274,64·211).
* **Quadratic loops.** Each deeper sibling pair of capacity c
  scans at most c² partners. Remove the four-instruction loop
  on a nonmatch. The two children together test at most c(c−1)
  earlier entries. An unequal iteration has at most seven
  instructions even on an equal low limb. The final equal exit
  is part of production. This gives 11P′. Each root child append
  attempts at most 256 records, with at most ten ordinary
  instructions per unequal record in the new loop. An early
  duplicate or overflow consumes the pending slot's allowance.
* **Linear work.** For clarity, one can allocate the 1024 cycles
  per nonroot entry as follows. There is only one list. A
  supplier request either returns the next distinct slot or
  belongs to the single unfinished descent ending in a miss.
  There are at most C returns and at most C unfinished requests.
  Initialization of a frame is charged to its first available
  slot even if unused. The HT band loop has at most 115 words
  and at most one M operation per frame, the owner loop at
  most 25 words. Allow 160 per slot for this. Allow 2·32 for
  seek through descent, 48 for resume through the first scan,
  64 for the final empty scan and advance, and 96 for a resumed
  deeper match and operand orientation. Match returns are
  bounded by the output cap of the parent. Immediate root matches
  are paid separately below. Allow 200 for construction and
  save. From tip through the start of full the ordinary span
  excluding the external menu is under 156, with the short
  branch to append and its final exit fitting in the remainder.
  Add two HASH calls per entry even though only the double
  tips need both. The sum is 892. The remaining 132 per slot
  cover the fixed launches, clears and last incomplete transfers.
  There are at most four head clears at 389 cycles each, and
  fewer than 280 ordinary cycles outside the repeated frame
  loops per launch. Even one reached search has over 54000
  allocated entries.
* **Offers.** An already saved root cursor takes fewer than 56
  instructions through seek, join, have, the helper, orientation
  and the branch to offer. A newly supplied item has its resume
  charged above. From offer through the return or continuation
  allow 56 more words excluding the judge. For each of the four
  judges the entry through the no arm occupies 76 words with
  five M operations. Even charging the HASH word twice costs
  at most 56+56+91+130 = 333. The issued credit decrements
  exactly once before the callback. Stopping at full or missing
  on a bucket does not replenish it.
* **Hit and exit reserve.** Each search enters the hit arm at
  most fourteen times. It accepts, refuses and increments PAD,
  or exits. The sum split crosses at most 436 counts at up to
  20 cycles each. The two half decoders together output at most
  22 digits with widths at most 54. Allow 16 cycles per trial,
  one 64-step division loop with at most ten ordinary instructions
  per iteration, and 2000 cycles for the remaining straight
  code, start count and pair mask. These fit 65536 extra cycles
  per hit, using the loaded counts and valid-rank invariant.
  The path to HT2 costs at most [6058](../../src/SignLogToHT22752.lean).
  Subsequent paths have at most ten edges apiece and each divide
  again takes 64 iterations. The reveals copy at most 22 marks
  each. Even a million extra cycles cover these paths, opening,
  the six handler alternatives, retry reload and final dispatch.
  [PackRun.run](../../src/SignPackRun.lean) supplies 80441 on
  the unchanged pack and exit instructions. In total
  4·14·65536 + 6058 + 1000000 + 80441 < 16000000.

The per-body ceiling used below is 4,000,000,000 cycles. A paid
visit also uses its selecting scan, charged separately.

### Whole run

The [target and history path](../../src/SignLogSaltHistory2752.lean)
costs one HASH and at most 101 + ticks + 322 ordinary cycles
from the scan head through the skip or payment cut.
[ticks](../../src/Alias29DigestGateDispatch.lean) is at most two.
The comparison at 1368 uses the loaded limit. With at most
fourteen prior failures the same history bounds apply. Allow
600 cycles per scan and a separate million for terminal control.

On any path with k payments, k ≥ 1, every scan **up to the last
payment** has index below n_(k−1). The advanced
counter at that payment is at most n_(k−1), since otherwise the
payment could not have started. Any subsequent scans run only
below the smaller nₖ, or there are none. For k = 0 take n₀.
There are at most 15 payments and hence at most **70,023,600
offers**. A uniform run bound is

    4500000000 + 600 n_max(k−1,0) + 4000000000 k + 1000000.

It increases with k because 600·2^21 < 4,000,000,000. At k = 15
the scan count is at most 2^22. The resulting **67,017,582,400**
leaves **1,701,894,336** cycles. This proves room on the paper
invariants even for arbitrary valid inputs and arbitrary tables.
It also pays for every instruction up to termination.

## 4. Price of the extra exits

### A root child bucket

On the independent output arrays from
[Local rows](Uniform2754WorkerThreeLocalRows.md), take the c
potential entries in a root child before conditioning on any
success. For a fixed residue of modulus m each independent
low 120-bit value hits with probability at most p = 1/m+2^−120.
For its count X, E[2^X] ≤ (1+p)^c by multiplication. An observed
overflow requires at least 257 such entries. Union over two lists
and all labels gives

    δ ≤ 2m (1+p)^c / 2^257.

This uses the comparison with the independent arrays **up to**
the first repeat or shortage. The corresponding defects are
already paid separately. No assumptions about independent
residues conditioned on a successful search are needed.

| Row | c | m | δ below |
|---|---:|---:|---:|
| Owner | 12250 | 128 | 2^−111 |
| HT0 | 11800 | 124 | 2^−112 |
| HT1 | 9270 | 78 | 2^−79 |
| HT2 | 10988 | 90 | 2^−74 |

Return on the first full costs no additional term. It can occur
before the Nth draw only on a first-list shortage, which the
[O or N argument](Uniform2754WorkerThreeLogTail2752.md#2-first-pass-probabilities)
already covers. An immediate child twin is within the existing
repeat term. If the O prefix is available on an enlarged shortage,
charge overflow separately before using those O draws. The same
argument leaves F(N)+δ as a row ceiling. Earlier stops use no
extra HASH calls. Successful visits are a subset of the original
first-pass successes with identical choices on that visit.
The upper success price still applies. For the two changed rows
use F(N)+δ in the physical failure price. For HT1 and HT2 these
rates are already below B. The [moment calculation](Uniform2754WorkerThreeLogTail2752.md#4-physical-order-and-the-sign-moment)
still rounds up to 65505.498629. The old 26-level price dominates
the shortened loop by paying unused continuations of value at
least one.

### Joint scan and payment exhaustion

Use the good-key weight and the conditional row comparison in
[the tail note §3](Uniform2754WorkerThreeLogTail2752.md#3-exhaustion-and-the-mark).
For at most fourteen prior failures, a lower bound a for selecting
and an upper bound v for a paid retry **per scan** are

    a = 123456/10^10 ≤ α−14D,     v = 98704/10^18 ≥ α Σ (F(N)+δ).

Here α is the acceptance probability and D is lastMax. The
calculation uses the enlarged row rates, not just the old
shares. Put u = 1−a. Charge reaching 15 retries at most
(v/a)^15 by summing arbitrary preceding skips. This is less
than 2^−403.

There is also a first scan-limit stop at each j from 0 to 14.
One must count retries that **jump across** the newly reduced
limit. Let bⱼ = n_max(j−1,0). If all j retries already occurred
by nⱼ, the possible retry indices form a j-subset of the first
nⱼ scans. If the jth retry occurs at t > nⱼ, it stops immediately,
with t ≤ bⱼ. Then its index is the maximum of the subset. Each
subset specifies the entire sequence of skips and retries up
to that stop. There are at most binom(bⱼ,j) subsets and at least
nⱼ−j skips in each sequence. This also covers j = 0. Thus the
probability of all the charged stops together is at most

    (v/a)^15 + Σ_{j=0}^14 binom(bⱼ,j) v^j u^(nⱼ−j).

The individual scan terms are below 2 raised to the negatives of

    597 578 560 543 526 510 495 480 466 452 439 427 416 407 399.

Adding before rounding gives at most **0.041151057939 × 2^−395**.
This is the joint upper bound for these stops with the good-key
event for each fixed key and message. A physical completeness
theorem must still show that good keys have no other unmodeled
failure exits. In particular port the setup, issued output, pack
success and address preservation arguments. Replace the old
rectangular `Room` and `gaveUp` by the absolute-counter test
and its first-crossing recurrence. The smaller budget changes
the scan invariant on resume. The arithmetic alone does not
supply the machine-to-row correspondence.

## 5. Reproduction

Run in a checkout with the log image identified in §2. No Lean
build or generator change is required.

    python3.11 -IB docs/reduction/scripts/Uniform2754WorkerThreeLogTail2752.py
    python3.11 -IB docs/reduction/scripts/Uniform2754WorkerThreeLogCap2752.py --words

The latter check runs the frame initializers over dirty memory,
compares every emitted ordered pair with alternating enumeration
on test lists, exercises a repeated full value and 256 versus 257
equal labels, and tests resume and cutoff crossings at all six
sites. It also checks the pricing inequalities and unrounded
first-crossing sum with rational upper bounds.

Optionally pass `--runner` followed by the executable built from
[tools/rv-run.cpp](../../tools/rv-run.cpp) per its header. The
companion uses the runner's default public key-generation and
message fixtures, stores the temporary images in a temporary
directory, compares both 2,752-byte signatures and checks the
common result with the [Python verification model](../../tools/check_verifier_image.py).

| Public fixture | Instructions | Cycles | HASH calls |
|---|---:|---:|---:|
| Original log image | 890191077 | 1446429084 | 3813284 |
| Proposed words | 547853695 | 1104091702 | 3813284 |

Both signatures have SHA-256
`b9042044ad1f66e60feddacbcdc9faa0042650ac28e2ac49bf417116970fbb85`.
This fixture checks one common issuing path. The whole-run
ceiling in §3 comes from the control and capacity counts.
