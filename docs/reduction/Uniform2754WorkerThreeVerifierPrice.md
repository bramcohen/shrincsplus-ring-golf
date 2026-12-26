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

Use [`Segment`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationSegment.lean#L12-L37),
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

Charge four for an [M instruction](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Riscv.lean#L148-L153)
and one for each other ordinary instruction, including jumps and
taken or untaken branches. HASH is charged separately. Every
[reject](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageCode.lean#L54-L59) costs three, including
HALT, after its deciding branch.

## 2. First segment, including a noncanonical high strip

### 2.1 Up to the divisions

Retain the reader, HASH and gate steps of
[`Verifier.digest`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImage2752.lean#L56-L80) as in Accepted
bytes §2. The one HASH at 4220 has the message and the actual
92 salt bits. After any answer the prefix ending just before PC 4368
has cost `215−130 = 85` in ordinary cycles. This uses the call and
[gate steps](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29DigestGateSteps.lean#L18-L37) in the proof,
not an inference of a trace from equality of costs. At 4368 pay
one for the branch. A zero flag exits for a total of 89. Otherwise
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

## 3. Ring, owner and layer entry

Use the [ring listing](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImagePath.lean#L18-L40) and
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
The loads after HASH commute with its answer write as in Upper
verifier trace §3.1. Thus
[`DrawArithmetic.charges`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/DrawArithmetic.lean#L25-L34) gives
at most 38 for the division. Loading the limit and branching
give 66 up to the test inclusive. Rejecting now costs at most
69 in all, skipping the whole decoder and subsequent work.

On passing, the reduced index and quotient are the
[`InputWords`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SplitDecoderDraw.lean#L39-L53) for this same
answer, with the layer register intact. Apply `fromDraw` at
8420 with the loaded bank, retaining the actual steps and
[`Done`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SplitDecoder.lean#L48-L66). Its price is bounded
by [`allowance`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SplitDecoder.lean#L30-L38). The four bounds
are 11928, 10968, 11903 and 10993. The returned digits are in
range and sum to V by `Done.total` with the
[rank bound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/RankFrontDraw.lean#L17-L26). The decoder
uses no HASH.

For [`check`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L31-L38) at 8712 the
first seven instructions cost ten, the expansion sixteen, then
three and a branch. A failed leaf-sibling test exits at 33
ordinary cycles from 8712. A pass has an in-range sibling and
eight more words for the stores and pointers. Four coverage
setup words bring the total to 42 at PC 8844. The inlined [coverage loop](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/CoverageCode.lean#L42-L61)
has nine iterations of 15 cycles and then three final words
and a branch. The return is omitted. Thus a pass costs
`42+9·15+4 = 181` and a coverage reject costs 184. Neither
gate can continue into the chains unless it passes.

### 4.2 Column loops

At 8920 the execution has the column order and counts in
[`chains`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L40-L74). As in Upper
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

For [plain](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ChainDigitCode.lean#L113-L140), the loop test,
five pack words, eleven answer words costing 14, and a jump
cost 21. Pay one more for the exit test. For [folded](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/FoldRoundCode.lean#L120-L158),
the halfword load, seven pack words, eleven update words costing
14, and the back edge cost 23. There is one separate initial
test. Both finish with three words, eight save words and one
column branch.
The first [pair writes](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/PairWriteCode.lean#L67-L98) cost
`5 + 6·15 + 2` plus a possible 13. The folded groups have
lengths 4, 2 and 3. With `D` the sum of plain digits the total is

    4 + 97 + 1 + 33 + 18 + 9·55 + 51P + 13(P mod 2)
          + 21D + 23(V−D)
    ≤ 648 + 51P + 13(P mod 2) + 23V.                             (5)

### 4.3 Leaf

At [`leaf`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerifierImageChains.lean#L76-L85) spend 19 for the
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

On passing, the ordered pair supplies `Nodes`. Follow the
three binds of [`RootPackets.run`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/KeygenRootPackets.lean#L339-L356).
Its 431 cycles include three block charges, so 41 are ordinary.
In particular the supplied key at 32 and 40 is untouched for
every reply. The last answer and registers give `PackInput`.
[`RootPack.run`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/RootPackSteps.lean#L102-L110) takes 49.
[`KeyExit.run`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/KeyExitSteps.lean#L86-L96) gives
[the nine steps and final mode](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/KeyExitSteps.lean#L20-L28)
whether the keys agree or differ. The final ECALL costs one
in both cases. This proves the bound `95+41+49+9+1 = 195`
and a terminal segment with postcondition False.

## 6. Composition and the message checkpoint

For each continuation of the first segment take the actual
column and row of §1. Apply
[`candidate_stages`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationStages.lean#L15-L41)
with [these short flags](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationBlockCount.lean#L23-L37).
Construct `Phases` by taking the costs in §1 and the sums
of all later costs as the remaining budgets. At the final
stage use the false postcondition of §5.2, with no remaining
obligation on any state. Thus `Phases` has an ordinary budget of
112584 immediately after the first segment. This
uses one segment per upper layer directly. There is no need to
divide the draw and chain calls among smaller nominal stages.
Use `CheckedPath` and quantify over all inputs to conclude (1).

By [`verify_whole_run` and `verify_limits`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/VerificationWholeRun.lean#L80-L123)
with `candidate_counts`, the digit sum 1662 is exactly
`1660 + singles`. The cycle price is

    204005 + 130·2257 = 497415 < 550400 < CYCLE_LIMIT.

The [integer compression test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Verification2752.lean#L15-L29)
has `5024·2257 ≤ 11340992 < 5024·2258`, hence the compression
limit follows as well. The smaller ordinary ceiling here also
fits the earlier allowance 249504. In particular there is no
unfinished verifier run at contest fuel.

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

## 7. Reproduction

Run from `docs/reduction` with Python 3.11 or later.

```sh
python3 -IB scripts/Uniform2754WorkerThreeVerifierPrice.py
```

The [integer check](scripts/Uniform2754WorkerThreeVerifierPrice.py)
uses (2)–(6), checks the four stage lists and enumerates the
small leaf ranges. To check the instruction counts as well, use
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
