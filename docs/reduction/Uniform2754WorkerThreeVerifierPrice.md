# An all-input price for the 2,752-byte RV64 verifier

Unrefereed paper proof for the public [verifier image](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImage2752.lean#L13-L45)
at `a37ff80d8f24f108da3adcf070232593c1848c4c`.
It uses existing Lean lemmas and counts the remaining instructions
below. No new Lean proof of the whole run is claimed.

**Result.** For arbitrary keygen and signing images `kg,sg` put
`s = submission kg sg Verifier.image`. For every verifier input,
including arbitrary 2,752 bytes, the claim is

    CheckedVerify s VerifyPlan.candidate 204005.                   (1)

Consequently at most 2,257 compressions and 497,415 cycles are
used for every hash. The margin under 550,400 is 52,985 cycles.
The run finishes, possibly with rejection. The whole allowance
applies before deciding whether a signature is covered by the signer.

## 1. Cuts and quantifiers

Use [`Segment`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationSegment.lean#L12-L45),
[`CheckedPath` and `Phases`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationWholeRun.lean#L24-L65).
In the table a boundary names the next PC. For the upper loop
it also names the layer index. Let `col = lf₁` and `row = lf₃`,
the two leaves determined after the first answer. Set

    a = [col ≥ 960],  b = [row ≥ 312],  k = a + 2b.

| From | Boundary | Blocks | Ordinary cycles at most |
|---|---|---:|---:|
| 4096 | 6496 | 1 | 91421 |
| 6496 | 7260 | 544 | 18593 |
| 7260 | 8188, HT0 | 4+a+b | 454 |
| 8188, HT0 | 8188, HT1 | 445 | 24168 |
| 8188, HT1 | 8188, HT2 | 408−a | 22589 |
| 8188, HT2 | 8188, HT3 | 445 | 24195 |
| 8188, HT3 | 12000 | 407−b | 22390 |
| 12000 | HALT included | 3 | 195 |
| Total | | **2257** | **204005** |

At every cut choose the postcondition to consist of the actual
states that reach it from the given starting state with any sequence
of answers. Keep the segment's entry data as parameters. Equivalently
keep the prefix of answers as an existential witness. A repeated
request need not receive a repeated answer for (1).

Here is the induction used for these sets. Unroll each bounded
loop in the sections below with its remaining iteration count.
Read every ordinary stretch with [`Steps` as used by `Segment.steps`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationSegment.lean#L24-L32).
At a one-block query apply `Segment.hash` with one block spent,
take an arbitrary 256-bit word and continue from `writeHash`.
At each such step the remaining bounds used for the alternatives
are uniform. One may first count each path exactly and weaken
each alternative to the common remaining budgets. At an ordinary
cut use `next`. An early rejection uses `stop` including one
cycle for its last ECALL. There is then no continuing state on
that branch. A failed fetch or ordinary fault also ends a path
with cost zero or one respectively, by [`execute`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Riscv.lean#L201-L223).
Any such prefix is covered since ordinary instructions cost at
least one, and the query sites below have valid hash arguments.

This is a forward reachability argument. For the register, data and
address calculations use the local inductions in
[Accepted bytes](Uniform2754WorkerThreeBytes.md) §§2–4,
[Ring and owner trace](Uniform2754WorkerThreeRingTrace.md) §§2–4
and [Upper verifier trace](Uniform2754WorkerThreeUpperTrace.md) §§2–7.
Their trace conclusions assume success. Here at every gate we use
only the input invariant, keep both branches and establish the next
invariant on the continuing branch. None of the counters, nonces
or pointer bounds below needs a later successful comparison.

Here are the gates for this induction. The tests refer to the
values computed **on entry** to each branch. Every rejecting
ECALL in the table has x5 set to one. The first three rows
precede any decoded-digit assumption.

| First instruction of test or block | Input available locally | What the continuing branch gains |
|---|---|---|
| [4368](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageCode.lean#L70-L75) | `Parsed` on the unconstrained answer | Accepted digest and saved token |
| [6480](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageCode.lean#L141-L146) | OR of last quotient limbs, all fields already bounded | Zero remaining quotient |
| [Layer draw](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L18-L25) | 144-bit prefix of any answer divided by NX | Quotient below the row limit |
| [Sibling and coverage](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L27-L37) | `Done` after division, then the expanded sibling | High digit below 131, then coverage of all required pairs |
| [Path sibling](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L45-L69) | Bounded node and positional descriptor | On the non-power branch a rebuilt low part below `2^120` |
| [Top](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L90-L102) | Key, saved token, last node and decoded quotient | High digit below 131 |
| [Last comparison](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/KeyExitSteps.lean#L20-L29) | Supplied and packed key, regardless of equality | Both outcomes halt |

The row for 6480 uses only (2) and the long division through
the final field. At the draw the rank is below NX by remainder
even before checking the quotient. Coverage uses bounded digits
obtained before its test. A power-of-two sibling has no range
branch. The other path test takes place before the high digit
is inserted. No leaf computation is used to establish a digit
bound. The per-gate counts below include each possible early
exit at the point where it can occur.

Charge four for an [M instruction](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Riscv.lean#L148-L153)
and one for each other ordinary instruction, including jumps and
taken or untaken branches. HASH is charged separately. Every
[reject](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageCode.lean#L54-L59) costs three, including
HALT, after its deciding branch.

## 2. First segment, including a noncanonical high strip

### 2.1 Up to the divisions

Use the prefix of
[`Verifier.digest`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImage2752.lean#L47-L82)
as in Accepted bytes §2. In more detail,
[`SaltReader.initial`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SaltReader.lean#L45-L55)
for `(0,64,64,28)` gives the first 14 ordinary instructions
up to PC 4152. The 17 ordinary instructions of
[`VerifyDigest.call`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifyDigestSteps.lean#L36-L57)
prepare the actual message and 92 salt bits at PC 4220.
Use [`Ready.segment`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifyDigestPaths.lean#L29-L36)
to take the one HASH with an arbitrary answer. Then use
[`DigestGate.full`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29DigestGateInit.lean#L44-L69)
for 36 instructions costing 54. This gives
`14+17+54=85` ordinary through the entry to 4368, with
the gate registers from the actual answer.
At 4368 pay one for the branch. A zero flag exits for a total of 89. Otherwise
two more words save the token and give 88 through the entry.
The passing flag gives the digest bounds of Accepted bytes §2.

The first 27 words of [`position`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageCode.lean#L77-L96)
include six M operations, costing 45. Profile 0 takes the first
branch to its box. Profiles 1 and 2 use one or two further triples
of a two-word immediate and a branch. Profile 3 uses the same
three tests as profile 2. The boxes cost 20 for profile 0 and
21 for the others, with three M operations each. After the box
take 0, 1, 2 or 3 jumps respectively. In order this gives
`66,71,75,76`. In particular these charges are coupled to `k`.

[`ringDigits`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageCode.lean#L98-L103) is straight-line
code with 282 words and 38 M operations, hence costs 396.
The four leaves, route, depth, token and profile are now fixed.
The alphabet lookups give 47 bounded digits summing to 147 and
guard digit `g ≤ 22` by Accepted bytes §2.2. None depends on
a successful high-strip test.

The 38 can also be checked by the following PC lists. For
each word the opcode is 51 and bits 25 through 31 encode
one. Group by bits 12 through 14. In the repeated portion
let `i=0,…,4`, visiting both PCs per i.

| Operation | PCs |
|---|---|
| MULHU and MUL | 5136 and 5140 respectively |
| DIVU | 4904, 4920, 4984, `5192+80i+(0 or 16)`, 5592, 5668, 5732, 5796 |
| REMU | 4916, 4980, 5044, 5128, 5132, `5188+80i+(0 or 16)`, 5588, 5664, 5728, 5792 |

These count `2+17+19`. The [listing](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageCode.lean#L95-L102)
uses legacy slices with five alphabet bases and a divisor.
Only the words in the actual image are counted.

### 2.2 Counting leading zero limbs

Use the [actual descriptor order](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageData.lean#L48-L79)
for this profile. Number the 143 fixed records then 36 path records
by `i=1,…,179`. Write `rᵢ,pᵢ,wᵢ` for the high radix, bit start
and low width. The high strip initially has 203 bytes, or 1,624
bits. Use this integer recursion, charging the old length first.

    X₁ = 2^1624 − 1,   L₁ = 51
    Xᵢ₊₁ = floor(Xᵢ / rᵢ)
    Lᵢ₊₁ = Lᵢ − [Lᵢ > 1 and Xᵢ₊₁ < 2^(32(Lᵢ−1))].              (2)

The [machine](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageCode.lean#L103-L119) drops **at
most one** top limb per division. Suppose the actual integer and
length are `x ≤ Xᵢ` and `l ≤ Lᵢ`. The high-to-low division of
Accepted bytes §3.1 gives `floor(x/rᵢ) ≤ Xᵢ₊₁`. If `l < Lᵢ` then
even an unchanged l fits the new bound. In the equal case, whenever
(2) decreases the length the actual quotient also has zero top
limb and the machine decreases it too. Induction proves (2)
dominates the limb count on arbitrary input. In particular it
works before the canonical check, including the all-ones input.

For each field charge

    8 + 15 Lᵢ + 10 + 8 [pᵢ mod 64 ≠ 0] + C(wᵢ) + 1,
    C(0)=12,  C(62)=16,  C(100…121)=17.                         (3)

There are four setup words and at most four words after the limb
loop. Each limb costs nine words plus six for DIVU and REMU.
[Extraction and combination](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageCode.lean#L120-L139)
use ten words, eight more for a misaligned bit start, then the
width branch and six common stores or increments included in C.
The last one in (3) is the field loop branch.

The [copy](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageCode.lean#L104-L109) and
[loop setup](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageCode.lean#L141-L146)
add `8 + 5·203 + 1 = 1024`, six for the three initial constants,
eleven between the two loops including one MUL, and one for the
final quotient test. Allow three more for a reject. The fixed
part is thus `1042 + 3`. The test allows continuation to 6496
only when the last quotient vanishes, giving the canonical records
of Accepted bytes §3.2 and preserving all the data of §2.1.

| k | Σ Lᵢ | Unpack with reject allowance | Passing digest through end of segment |
|---:|---:|---:|---:|
| 0 | 5472 | 90871 | 91421 |
| 1 | 5471 | 90856 | 91411 |
| 2 | 5469 | 90826 | 91385 |
| 3 | 5468 | 90811 | 91371 |

Thus 91421 works before knowing a, b or even whether the digest
passes. Already for profile 0, charging a fixed 51 limbs
per field would add `15(179·51−5472) = 54855` to this proof,
more than the final margin.

To reproduce the limb sums without a trace, partition the
179 records after numbers 45, 90 and 135. The four partial
sums in (2) are `2089,1644,1198,541−a−3b`. The upper
length L is one only at records 178 and 179.
The published integer check takes one division per record
and checks both statements in all four profiles.

We will use a saving of **256** for a finer split in §6.
In (3) the eight includes four for the code after the limb
loop. In the [actual end of `divide`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageCode.lean#L112-L118)
the load and first branch cost two. If the high limb of
the quotient is zero, a length test costs one more and
a decrement, when taken, costs one more again. Write u
for the number of decrements and v for zero high limbs
seen at actual length one. Thus this part costs at most
`2·179+2u+v`. There are at most 50 decrements. At most
two terms of v are at `Lᵢ=1`. Every other term of v has
an unused limb in (3), saving at least 15 for that record,
of which use just one. The net saving against four per
record is therefore at least
`2·179−2·50−2=256`. This reasoning is unchanged when
the last quotient test fails. For a path that stops before
completing the loops the bound also holds. In particular
a digest rejection costs only 89. On a prefix take u and v just
through that prefix, still allowing the first two words
at every unvisited record. A stopped branch consumes no
further allowance. The same argument applies if a field
ends at a miss or fault. Any attempted decrement is a
register ADDI with no memory access.

## 3. Ring, owner and layer entry

Use the [ring listing](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L18-L38) and
the invariant of Ring and owner trace §2.2. The 46 forward
iterations read only the fixed route, cap and digit data. On
the reverse pass the selected counts are strictly positive.
They total `352+g`, with the three cases of special interest being
the initial guard (no preceding pair call), the possible degree
34 on its first unary call and the nonce OR on the row-1 pair.
Every nonzero mate count gives that many calls. A zero mate
keeps the mark with no call. Their sum is `147−g`. The pair count
is 45. HASH writes to 4160, disjoint from counters, route table,
records and instruction fetch. Each reply is immediately projected
to the prescribed range and cannot alter the counts. Thus for
any sequence of replies the total is `352+g+147−g+45 = 544`.

Specifically, the 23 initial words and 21 after the forward loop,
at most 21 per forward iteration, 44 per pair plus one OR, 29
per selected unary plus at most one extra word, at most 30 for
each row's saving, ordering and loop controls, and 27 per mate
unary give

    44 + 46·21 + 45·44 + 1 + 29(352+g) + 1
        + 46·30 + 27(147−g) ≤ 18593.                             (4)

Here is how (4) and the root cost correspond to the code.
All intervals exclude the end PC. Use the actual relocated
[`ring`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L15-L38) and the
loop tests in Ring and owner trace §§2.2 and 4.

| Interval | Ordinary charge on one visit |
|---|---:|
| 6496–6588, 6672–6756 with jump to 6928 | 23 and 21 |
| 6588–6672 | 19 plus at most two optional subtractions |
| 6756–6928 | 44 plus the row-1 OR |
| 6928–7040 | 29 plus a possible wide setup |
| 7040–7100, or branch to 7200 | 15 |
| 7100–7200 | 27 |
| 7200–7260 | 9 or 15 |
| 7260–7308 | 12 |
| 7308–7420 | 30 |

In the last line the
[inline merge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L28)
consists of the two straight-line lists and a HASH between
them. [`PathMerge.counts`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PathMergeCode.lean#L111-L120)
gives 17 ordinary before the call and 13 after it. The
return word of `PathMerge.code` is absent and uncharged.
The HASH sites from the pair through the owner are 6888,
6992, 7156 and 7376. Each of the four blocks has one REMU,
at 6904, 7008, 7172 and 7396 respectively, accounting for
three extra ordinary cycles apiece beyond the one per word
other than HASH. This gives `12+17+13=42` for the root and
the same 30 for a parent merge. These are counts. The
caller still has to put the ordered arguments in registers.

Put `d=4+a+b`. Starting at 7260 take the owner root and
[owner climb](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L79-L89). Each of the
d path moduli is a power of two, so each sibling takes the
24-cycle branch in §5 below. Each answer projects to a valid
next node independently of its value. There are `d−1` parent
merges. The final ordered pair is passed forward without
another call. With `o<2^d` the owner index, the ordinary cost is

    42 + 11 + 32d + popcount(o) + 40(d−1)
      = 72d + 13 + popcount(o) ≤ 451.

This is the count in Ring and owner trace §4. Charge the three
[layer setup words](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L100-L104)
here as well. This reaches 8188 with `x23=0`, the HT0 row in x4
and the owner slot cursor in x24. The segment costs d blocks and
at most 454 ordinary cycles. Its last two nodes are in range even
if the draw about to consume them will fail.

## 4. Each upper layer through its leaf

Use one whole layer per segment. Write `P` for its number of
plain columns and `V` for its target sum. For HT0 through HT3
these are `P = 12,13,12,13` and `V = 435,396,434,397`.
Use the address and register invariant of Upper verifier trace
§2. In particular `x23=l`, `x4=rows+272l`, the path cursor is
current and the [decoder bank is loaded](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImage2752.lean#L42-L45).
The only modifications to memory are the scratch updates listed
there, below the bank. The signature records, key, saved token,
profile and coordinates are preserved. In particular all pointers used after a HASH have
the bounds in that invariant.

### 4.1 Draw and gates

At [`draw`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L18-L25) spend 23 ordinary
cycles, one HASH, three loads and the cost of the 144-bit division.
At the ECALL, `x10=4096`, `x11=64`, `x12=4160` and `x23=l`.
[`writeHash`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Riscv.lean#L178-L181)
writes only the four answer words at 4160 through 4184 and
advances the PC. In particular `x12` and `x23` are unchanged.
The loads at 8284, 8288 and 8292 read the immutable row
at offsets 0, 8 and 16 into `x13,x14,x30`. They commute with
the answer write as in Upper verifier trace §3.1. Thus
[`DrawArithmetic.charges`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/DrawArithmetic.lean#L25-L34) gives
at most 38 for the division. Loading the limit and branching
give 66 up to the test inclusive. Rejecting now costs at most
69 in all, skipping the whole decoder and subsequent work.

For clarity let x be the low 144 bits of the reply and
n=`newNX l`. By the [row layout](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageData.lean#L30-L46),
x13 and x14 read the high and low limbs of n, in the order of
[`DrawResidual.words`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/DrawResidualWords.lean#L13-L16),
and x30 reads the reciprocal. Use
[`DrawArithmetic.run`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/DrawArithmetic.lean#L68-L123)
on the auxiliary state of Upper verifier trace §3.1.
At PC 8400 its `Output` gives the quotient ⌊x/n⌋ in x29,
the remainder x mod n in x6:x5, and the same x23. These are
the [quotient correction](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationDrawCorrect.lean#L118-L126)
and [residual reduction](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/DrawResidualReduce.lean#L64-L72)
of the arithmetic proof. `ld x7,24(x4)` and the BLTU at 8404
preserve all four result and index registers. The branch tests
**the quotient** against `hits · newCT l` and skips the three
reject words on success. It implements the
[draw cutoff](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752Draw.lean#L18-L36).

The **rank bound** is independent of that test. By
[`widths`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752DrawDiv.lean#L28-L34), 0<n<2¹¹².
Thus x mod n<n even on a rejected draw, and the 112-bit conversion
preserves the remainder by [`rank_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/RankFrontDraw.lean#L17-L26).
On the passing path these unchanged registers give the
[`InputWords`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SplitDecoderDraw.lean#L39-L53) for this same
answer, with the layer register intact. Apply `fromDraw` at
8420 with the loaded bank, retaining the actual steps and
[`Done`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SplitDecoder.lean#L48-L66). Its price is bounded
by [`allowance`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SplitDecoder.lean#L30-L38). The four bounds
are 11928, 10968, 11903 and 10993. The returned digits are in
range and sum to V by `Done.total` with the
[rank bound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/RankFrontDraw.lean#L17-L26). The decoder
uses no HASH. More explicitly, among the 26
[divider words](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/DrawArithmeticCode.lean#L19-L30), the 73
[decoder words](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SplitDecoder.lean#L20-L22) and the 19
coverage words there is no SYSTEM opcode. Between 8188 and
8920 the SYSTEM instructions occur at 8280, 8416, 8792 and
8916 only. At the last three, [`reject`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageCode.lean#L54-L59)
has set x5=x10=1, hence they halt in failure with zero blocks by
[`execute`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Riscv.lean#L203-L217).

For [`check`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L31-L38) at 8712 the
first seven instructions cost ten, the expansion sixteen, then
three and a branch. [`expandSibling`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L39-L44)
contains three M operations and four ordinary arithmetic
instructions, with destinations x5,x7,x8,x8,x6,x5,x7.
It stores nothing. The two stores on the pass branch at
8800 and 8804 write the sibling to 4416 and 4424. The decoded
words and row survive. See Upper verifier trace §3.3 for
the 19-word proof ending before the branch at 8904.
A failed leaf-sibling test exits at 33
ordinary cycles from 8712. A pass has an in-range sibling and
eight more words for the stores and pointers. Four coverage
setup words bring the total to 42 at PC 8844. The inlined [coverage loop](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/CoverageCode.lean#L42-L62)
has nine iterations of 15 cycles and then three final words
and a branch. The return is omitted. Thus a pass costs
`42+9·15+4 = 181` and a coverage reject costs 184. Neither
gate can continue into the chains unless it passes.

### 4.2 Column loops

At 8920 the execution has the column order and counts in
[`chains`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L40-L73). As in Upper
verifier trace §4, the digit buffer and control row are separate
from the per-step writes. The plain countdown tests zero before
a step. In a folded column the pointer starts one halfword past
the last selected entry, tests equality before the first step, then
steps back two bytes per call. Thus each column of digit z makes
exactly z queries, including z = 0. No query changes the countdown
or the number of columns. Even if marks and replies repeat, the
number of occurrences is V.

Here are the ordinary charges. PC ranges exclude the named
end unless a branch goes back to the start.

| Piece | Ordinary cycles |
|---|---:|
| Initial setup at 8920 | 4 |
| One plain column, 8936 to 9212 | `38 + 21z + 1 + 12` |
| Pair writes and odd test, 9212 to 9652 | `97+13(P mod 2)` |
| First group increment at 9652 | 1 |
| One folded column, starting at 9656, 10092 or 10468 | `42 + 1 + 23z + 12` |
| Two pair writes, cursor and next increment, 9960 to 10092 | 33 |
| One pair write, cursor and next increment, 10396 to 10468 | 18 |

For [plain](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ChainDigitCode.lean#L113-L141), the loop test,
five pack words, eleven answer words costing 14, and a jump
cost 21. Pay one more for the exit test. For [folded](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/FoldRoundCode.lean#L120-L175),
the halfword load, seven pack words, eleven update words costing
14, and the back edge cost 23. There is one separate initial
test. Both finish with three words, eight save words and one
column branch.
The first [pair writes](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairWriteCode.lean#L67-L99) cost
`5 + 6·15 + 2` plus a possible 13. The folded groups have
lengths 4, 2 and 3. With `D` the sum of plain digits the total is

    4 + 97 + 1 + 33 + 18 + 9·55 + 51P + 13(P mod 2)
          + 21D + 23(V−D)
    ≤ 648 + 51P + 13(P mod 2) + 23V.                             (5)

**The fee in the Lean chain.** The 42 at entry to a folded
column consists of one move, 20 words of `mark`,
[17 of `ChainDigit.setup`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ChainDigitCode.lean#L113-L141),
two row-cursor words and
[two of `FoldRound.Cursor.init`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/FoldRoundCursor.lean#L14-L47).
See [`absorb`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L39-L73).
For the pair writes [`PairWrite.price`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairWriteSpan.lean#L74-L84)
gives `6·15` for indices 0 to 5 and 13 at index 6 with
padding. The odd test and the writer setup are separate.

The generic
[`FoldRound.chain` and `decoded`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/FoldRoundChain.lean#L95-L141)
charge `fee+21` ordinary per query. In this caller the fee
is **two**. Put the loop boundary at a gate of
[`PairSelector.Half.code`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairSelectorHalfLoop.lean#L15-L38).
The gate is the initial BEQ or the BNE following the previous
body. At positive remaining count n+1, the cursor is
`x8+2(n+1)`. The test and the LHU from cursor minus two
cost one each. In the notation of
[`Half.enter`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairSelectorHalfLoop.lean#L104-L122),
`n<width−1` and the selected index is the schedule at n.
Indeed at current step st in a folded column
`st+(n+1)=width−1`, giving precisely `width−2−st=n`.
The selected halfword supplies x10 and leaves the other live
registers and memory alone. In particular these are the
selector costs at the `Caller.select` boundary.

The [body](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/FoldRoundCode.lean#L148-L175)
takes seven ordinary cycles, one HASH, then 14 ordinary
cycles. It decrements x16 by two, preserves x8 and does
not write the selector data. Thus this returns to the
back gate, with one fewer remaining. Compare
[`Chosen.again`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairSelectorHalfLoop.lean#L124-L133)
and [`Selected.round`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/FoldRoundChain.lean#L75-L93).
At exhaustion [`Half.exit`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairSelectorHalfLoop.lean#L75-L81)
costs one even for z=0. The ordinary part is consequently
`z·(2+21)+1`. Moving the first gate out front and charging
each back gate to the preceding round gives the same
`1+23z` in the table. Both counts give z one-block queries.
This reconciles the costs at the two boundaries. The
register and memory hypotheses of the generic loop are
the ones discussed in Upper verifier trace §4. The
calculation here does not assert an existing Lean
`Caller` instance for the image.

### 4.3 Leaf

At [`leaf`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L76-L86) spend 19 for the
header, 12 to copy six words, three for the call registers, four
for [selection](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationLeafCode.lean#L19-L33) and 14 for
the final eleven instructions including REMU. The one-call case
costs 52. HT1 and HT2 each have the extra eight edit words and
a second HASH. The selector uses the saved layer, independent
of both replies. The projection bounds the result as in Upper
verifier trace §5. This reaches PC 11008 with the node and the
saved path pointer still available.

## 5. Parents, handoff and exit

### 5.1 Sibling and tree price

For a path modulus m let `S(m)` be 24 for powers of two (including
one) and 91 otherwise. In the
[actual sibling block](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L42-L69) the
common work is six instructions and one branch. The power case
adds one mask and a 16-cycle expansion. The other case adds

* 34 for `splitPath` (16 instructions with six M operations),
* 29 for the residue (eleven with six M operations),
* 16 for the expansion,
* five for the high test and either reject or insertion and jump.

Thus S covers rejection at the low-part range test as well as
success. It is important here that only the non-power path has
this reject. On passing, Accepted bytes §4.1 gives the input
bound needed by the next parent or draw even for padded values.

For [`tree` and the handoff](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L87-L105)
use `cut=(512,960,512,312)` and `h=(8,9,8,8)`. For the actual
leaf `x` at layer l put

    e = [x ≥ cut_l],    r = h_l − e,    i = x − e·(cut_l/2),
    side = floor(i/2^r) ∈ {0,1}.

Here [`control` and `rowData`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageData.lean#L30-L46)
put the ninth word, the cut, at x4+64. The stride is 272.
The twelfth word at x4+88 is h. The cuts agree with
twice [`Cycles.deep`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29Cycles.lean#L15-L16).
HT0 and HT2 have `e=0` because both leaf indices are
strictly below 512. At HT1 and HT3 these are exactly a and b
by [`VerifyPlan.coupled`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationBlockCount.lean#L23-L38).
For an arbitrary raw index the corresponding
[`raw_bound`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationBlockCount.lean#L70-L86)
would just be an upper bound. The stated path lengths here
use the actual index ranges.

Use the consecutive path moduli `m₁,…,m_(r−1+[l<3])` for this
layer in Accepted bytes §4.1. The first sibling came from the
leaf-sibling record in §4.1 of this note. With `pop` the number
of set bits, charge the following ordinary cycles from PC 11008
to the next layer or PC 12000.

    11 + 3e + 47r + pop(i mod 2^r)
        + Σ_{j=1}^{r−1} (S(mⱼ)+1) + 6
        + (if l < 3 then S(mᵣ)+8+side else 0).                   (6)

Indeed setup takes 11 words plus three on the short branch.
The [parent](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L71-L83) takes eight
words plus the low index bit for ordering, six header words,
30 ordinary cycles for the [inlined merge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L27-L31)
and three updates. The index is shifted before forming the
header. The first parent stands alone. The following `r−1` each
include a sibling and the back-edge test. They each use one
HASH as does the first parent. The height increments by one
and is unaffected by any reply. The handoff has two control
words and four more for advance and the layer branch. The first
three layers add a sibling and an order by the remaining side
bit. The last layer goes directly to 12000. An early rejection
saves the rest of (6) and all unvisited calls.

The leaf ranges are `0 ≤ x < 512,992,512,412` respectively,
with e constrained by k. Taking the largest (6) over the
corresponding leaves gives

| k | HT0 | HT1 | HT2 | HT3 |
|---:|---:|---:|---:|---:|
| 0 | 676 | 882 | 743 | 643 |
| 1 | 676 | 813 | 743 | 643 |
| 2 | 676 | 882 | 743 | 573 |
| 3 | 676 | 813 | 743 | 573 |

Summing the pieces of one layer gives the table below. The
first column of costs includes the draw, decoder and coverage,
`66 + allowance + 181`. Both a rejected draw and a rejected
leaf sibling fit this part. The three extra cycles of a coverage
reject are covered by the unused column work.

| Layer | Through coverage | Columns | Leaf | Tree and handoff | Total |
|---|---:|---:|---:|---:|---:|
| HT0 | 12175 | 11265 | 52 | 676 | 24168 |
| HT1 | 11215 | 10432 | 60 | 882 | 22589 |
| HT2 | 12150 | 11242 | 60 | 743 | 24195 |
| HT3 | 11240 | 10455 | 52 | 643 | 22390 |

The block count is at most `1 + V + 1 + [l ∈ {1,2}] + r`.
The same a and b that increase d shorten r at HT1 and HT3.
This gives exactly the four stage allowances in §1,
independently of the four ordinary maxima.

### 5.2 Final segment

At [`top`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L90-L105) use the saved
token, supplied key and current node as in Upper verifier trace
§7. There are 69 static words, including 11 M operations. On
passing the high test skip three reject words and replace the
13 static order words by eight plus the side bit. This costs
`69 + 33 − 3 − 13 + 8 + side ≤ 95`. The rejecting path omits
three insertion words and all 13 order words, giving 86. It
makes no further calls. The side bit here is `[lf₃ ≥ 256]`
and can be one even on a long path.

The two uses of
[`expandSibling`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L42-L44)
have MULHU followed by two MULs, at 12032–12040 and
12144–12152 inclusive. The inherited 15-word slice has
REMUs at 12080, 12084, 12096, 12108 and 12120. Thus the
eleven four-cycle instructions are all before the reject.

On passing, the ordered pair supplies `Nodes`. Follow the
three binds of [`RootPackets.run`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/KeygenRootPackets.lean#L339-L359).
Its 431 cycles include three block charges, so 41 are ordinary.
In particular the supplied key at 32 and 40 is untouched for
every reply. The last answer and registers give `PackInput`.
[`RootPack.run`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/RootPackSteps.lean#L102-L132) takes 49.
[`KeyExit.run`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/KeyExitSteps.lean#L86-L120) gives
[the nine steps and final mode](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/KeyExitSteps.lean#L20-L29)
whether the keys agree or differ. The final ECALL costs one
in both cases. This proves the bound `95+41+49+9+1 = 195`
and a terminal segment with postcondition False.

In segment terms, use
[`merge_call`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/KeygenRootPackets.lean#L158-L198),
[`repeat0_call` and `repeat1_call`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/KeygenRootPackets.lean#L242-L267)
in that order. Each `Call.run` supplies the ordinary steps
before an ECALL. The other fields give the mode, fetch,
arguments and one-block query. Use `Segment.hash` and
`Call.reply` twice, then `Call.pack`. This gives
`34+3+4=41` ordinary with fresh universal quantification
over each answer, so the use of (1) does not impose
consistency between repeated calls.

## 6. Composition and the message checkpoint

### 6.1 Direct composition

For each continuation of the first segment take the actual
column and row of §1. Apply
[`candidate_stages`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationStages.lean#L15-L42)
with [these short flags](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationBlockCount.lean#L23-L38).
Construct `Phases` by taking the costs in §1 and the sums
of all later costs as the remaining budgets. At the final
stage use the false postcondition of §5.2, with no remaining
obligation on any state. Thus `Phases` has an ordinary budget of
112584 immediately after the first segment. This
uses one segment per upper layer directly. There is no need to
divide the draw and chain calls among smaller nominal stages.
Use `CheckedPath` and quantify over all inputs to conclude (1).

By [`verify_whole_run` and `verify_limits`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationWholeRun.lean#L80-L128)
with `candidate_counts`, the digit sum 1662 is exactly
`1660 + singles`. The cycle price is

    204005 + 130·2257 = 497415 < 550400 < CYCLE_LIMIT.

The [integer compression test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Verification2752.lean#L15-L29)
has `5024·2257 ≤ 11340992 < 5024·2258`, hence the compression
limit follows as well. The smaller ordinary ceiling here also
fits the earlier allowance 249504. In particular there is no
unfinished verifier run at contest fuel.

### 6.2 Explicit witnesses for the three stages of each layer

There is a stronger interface at the same ordinary allowance.
Here are witnesses on paper for
[`VerifyStages.Obligations`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationStages.lean#L184-L202).
Use the image of (1). After the first segment we must
supply a [`Tail`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationStages.lean#L123-L168)
with each layer split into three consecutive segments
having block ceilings V, L and `r+1`. Here
`L=1+[l∈{1,2}]` counts actual leaf queries. Starting the
first of these segments with both the draw and all columns
would require `1+V` blocks. The necessary change is **where
to put the two internal cuts**. A
[`Stage`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationStages.lean#L46-L75)
specifies precondition, postcondition, costs and a segment.
The intermediate conditions are chosen by the witness.
Use [`Stage.varying`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationStages.lean#L51-L74)
for **all three** fields of [`Layer`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationStages.lean#L122-L133)
with their declared limits, ordinary bounds from the table
below and reached-state predicates at the two cuts. In particular
the field named `chains` includes the draw. Its bound is on the
total number of blocks before the cut. Use the fixed bound
for all answers as in §1. In `varying` the existential costs
may be these same bounds for every starting state. This
construction needs no fixed list of digits before the draw.

First prove that the *last* column call belongs to the final
group of three. A path reaching 8920 has passed coverage by
§4.1. Use the actual inline loop as in Upper verifier trace
§3.3 and [`wide_iff`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/CoverageWords.lean#L95-L131)
for its valid word. Apply `Covers` at `p=pairs+2`. In
[`Row.cap`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2753CountScreen.lean#L39-L62)
this cap is width on the first six folded columns, and
one on the last three. All nine digits are strictly below
width by [the current geometry](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752ScreenCensus.lean#L43-L52).
So at least one of the last three is positive. Let t be the
number of trailing zeros in this group. Then `0≤t≤2`.
This uses no restriction on the number of zero starts.

Use the following two cuts.

1. End the first stage at PC 10672 **immediately before**
   the HASH in the last positive column's last iteration.
   The digit array and remaining count identify this visit.
   It is in the third `absorb` of §4.2, starting its column
   at 10468. The 42 words, initial gate, LHU and seven pack
   words put the ECALL at `10468+4(42+1+1+7)`. Earlier
   iterations return to the LHU. Exactly `1+(V−1)=V`
   blocks have been consumed. An earlier rejection ends
   the segment and has no postcondition witness.
2. On HT0 and HT3 end the second stage at 10772, entry
   to `leaf`. On HT1 and HT2 end it at 10912 immediately
   after the first leaf HASH at 10908. This costs exactly
   L blocks from the first cut, including the last column
   call. The third stage then has **one** leaf call and
   the r parents left, with the possible earlier stops in
   §5.1. Its exit is the same as for the whole layer.

All these cuts describe the actual run. Take the reached
states with their prefix witnesses as in §1. The first
cut uses only the decoded digits and the counters already
in force. The next cut uses just the layer index. Thus the
induction under `Segment.hash` may stop at these conditions
without choosing a future answer. If the last column
iteration is reached, the fixed instructions and bounded
scratch give the ordinary transitions to that gate for any
previous replies.

Here is uniform ordinary accounting for these boundaries.
Let A, C, F and T denote the four columns through coverage,
columns, leaf, tree and handoff, respectively, in §5.1,
using the tree entry **at this profile**. Write W for
the common width of the nine folded columns. Set

    Dmin = max(0,V−9(W−1)) = 0,18,0,19 in layer order,
    B = 34 [l∈{1,2}].

The lower bound follows from the sum of all digits. Equation
(5) before dropping `−2D` gives at most `C−2Dmin`.
From the first cut through the end of the columns, the
ordinary cost is exactly `27+55t`. Indeed the final answer
update costs 14, the exhausted back gate one, then 12 for
finish, save and the column branch. Every remaining column
is empty and costs 55. After these there is no further
pair write. The ordinary part of `leaf` through its first
HASH costs 34, all before that call. Hence use

| Field of `Layer` | Blocks | Ordinary |
|---|---:|---:|
| `chains` | V | `A+C−2Dmin−27` |
| `leaf` | L | `137+B` |
| `path` | r+1 | `F−B+T` |

For the first line the final 27 ordinary cycles are still
unspent on reaching the cut. For a rejected draw, sibling
or coverage test even `A+3` suffices, which is within
this line in each layer. Indeed `C−2Dmin` in layer order is
11265, 10396, 11242, 10417, all at least 30, so
`A+3 ≤ A+C−2Dmin−27`. The other lines cover any choice
of t. The layer therefore costs no more than its whole
profile charge plus `110−2Dmin`. This is obtained with
fixed stage budgets before seeing the draw answer.

Take the first segment as in §2 through 6496, with the
saving at the end of §2.2. It costs at most 91165.
After this cut the profile k is known and constant. Take
the first tail precondition to be equality to that
continuing state. The ring costs 18593 and the owner
with setup costs at most `16+73d` by §3. Use the table
above for each `Layer`, and the final segment of §5.2
with 195. At each boundary use the preceding postcondition
as the following precondition. Weakening within each
[stage](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationStages.lean#L62-L75)
gives the stated block and ordinary bounds, including for
any early stop. Thus the same witnesses cover every
continuation of the state at 6496.

| k | Owner | HT0 | HT1 | HT2 | HT3 | Tail including ring and final |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 308 | 24278 | 22663 | 24305 | 22462 | 112804 |
| 1 | 381 | 24278 | 22594 | 24305 | 22462 | 112808 |
| 2 | 381 | 24278 | 22663 | 24305 | 22392 | 112807 |
| 3 | 454 | 24278 | 22594 | 24305 | 22392 | 112811 |

Set `blocks=1, cost=91165, rest=112811` in `Obligations`.
Their ordinary sum is `203976≤204005`. A first-segment
rejection has no continuation. Otherwise take the actual
col and row and the tail just constructed. This proves
the local premise, on paper, for every input. Apply
[`VerifyStages.candidate_limits`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationStages.lean#L204-L220)
at `o=204005≤256990`, and
[`Draft.worst_case_2257`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752VerifySegments.lean#L84-L96)
on the very same premise. The submission has the specified
size by construction. These two Lean results are conditional
on the segment witnesses. Neither is by itself a checked
execution of this particular verifier.

### 6.3 The marked message

There is a useful exact separation for
[`Verifier.Paths`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierEvidence.lean#L14-L41). Fix a wire
whose salt is the low 92 bits and whose query is the actual
message call, and a coverage predicate. After (1) it suffices to
show, for every h, message, supplied key and buffer, that
`Issued.Parsed` for this coverage predicate implies a successful
verifier exit on that buffer. Split on this parsing condition.

* If the premise fails use
  [`CheckedPath.across`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationAcross.lean#L104-L113)
  and `Traversal.outside`.
* Otherwise take the successful path with this fixed h. Use
  [`Traversal.steps` and `Traversal.hash`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierTraversal.lean#L17-L42)
  along the executed prefix, paying the actual costs before
  subtracting them. Each prefix fits since the whole path fits
  and all charges are nonnegative. Use `Mark.message` on the
  actual first call of §2.1 and `Mark.other` on all later ones.
  At the exit the pending mark is gone, status is zero and
  at least one ordinary cycle remains. Apply `Traversal.accept`.

This supplies the traversal under the stated implication. It
leaves the implication itself, the inclusion of issued bodies
in the coverage predicate and the other machine fields to be
proved. Cost alone cannot establish that the signing algorithm
supplies a passing reply.

In particular [`Verifier.Paths.fields`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierEvidence.lean#L16-L40)
takes this traversal and inclusion, giving the cost and
issued-verification fields. [`MachineEvidence.ofTraversal`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierEvidence.lean#L42-L60)
also takes the signing, room and issuance premises. Nothing
in the change of boundaries weakens those premises.

## 7. Reproduction

Run from `docs/reduction` with Python 3.11 or later.

```sh
python3 -IB scripts/Uniform2754WorkerThreeVerifierPrice.py
```

The [integer check](scripts/Uniform2754WorkerThreeVerifierPrice.py)
uses (2)–(6), checks the four stage lists and enumerates the
small leaf ranges. It checks the partial limb sums, the saving
in §2.2 and the three-stage bounds in §6.2. The image option
also checks the M instruction positions, control words and the
costs on both sides of the new cuts. It scans the SYSTEM
opcodes including the decoder, checks the argument and rejection
words and compares the inline coverage prefix and branch against
their encodings. For each layer the coefficient of degree V in
the product of the digit polynomials 1+z+…+z^(widthᵢ−1) checks
the row's n. All 1746 individual folded digits match the packed
coverage test at their actual row offsets. The end mask shift,
six leaf loads and inherited top residue block are checked as
well. For the image check use
the [published export procedure](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/docs/VerifierImage2752.md#L68-L82)
and add `--image-dir ../../.build/verify`. The optional check
verifies the published digests of `code.bin` and `data.bin`, the
field descriptors for each profile and the sets of exit PCs,
ordinary charges and HASH counts for the pieces between loop
boundaries. It follows both directions of every conditional,
including combinations of comparisons that cannot occur for
real operands. For example, 62 and 63 also occur among the
syntactic costs from 8188 to 8420. Arithmetic gives only 59,
61, 65 and 66. The upper bound is the same.

This static walk visits 2,051 instruction addresses. The other
73 words are the [split decoder](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SplitDecoder.lean#L20-L23)
charged by its existing proof in §4.1. The walk checks local
prices. Loop counts, valid query lengths, register conditions
and the interpretation of the exit branches use the argument
above.
