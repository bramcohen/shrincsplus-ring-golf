# The 2,752-byte failure log, retry probability and fuel

**Result for the 8,006-word image.** A fourteenth refusal fails one
search. The two-counter model has ample room for those retries.
Its bound on the joint good-key and give-up event is below
2^−493 using just the old search prefixes, subject to the local
row laws in §2. The same first-list laws admit honest runs whose
ordinary instructions alone exceed 2^36. This invalidates the
universal fuel argument for this image. How much probability is
lost to an unfinished run on this particular image remains open.

The [bounded proposal](Uniform2754WorkerThreeLogCap2752.md) keeps the
same image size. Its worst-case signing cost on paper is
67,017,582,400 cycles. With the new stopping rule the joint
give-up bound is below 0.041152 × 2^−395.

## 1. Which run and which exits

Use the instruction string with SHA-256
`955d7e95a00bbb87c045ea7448fe2069c636a1e6f1a8fcae43256b5a23a025b5`
and `Signer.payload`. The string occurs both in
[SignLogImage](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ddec4c0a9e8d0bbe9ef7b4d5acf8b9a8fc8c7cc9/src/SignLogImage2752.lean)
and in [SignLogCode](https://github.com/bramcohen/shrincsplus-ring-golf/blob/8850cc44027742fa669053076eadd70d842f45ba/src/SignLogCode2752.lean).
The latter revision uses it in
[images2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/8850cc44027742fa669053076eadd70d842f45ba/src/Images2752.lean).
The former still uses the earlier signer in that definition.
Throughout, run the log image itself.

Fix the secret key and message before drawing the random oracle.
The desired event combines a false `KeygenTie.plan.lost` result
with absent output from `SignerLog.sub.run .sign`, on the same table.
There are three different comparisons.

* [KeyTail](https://github.com/bramcohen/shrincsplus-ring-golf/blob/8850cc44027742fa669053076eadd70d842f45ba/src/SignLogKeyTail2752.lean)
  prices model exhaustion using active first-pass rows.
* [MarkTail](https://github.com/bramcohen/shrincsplus-ring-golf/blob/8850cc44027742fa669053076eadd70d842f45ba/src/SignLogMarkTail2752.lean)
  uses `ActualCover` on **every** table with a successful top root.
  It requires model exhaustion whenever the physical run has absent
  output. [Submission.run](../../src/ShrincsGolf/Programs.lean)
  has absent output also on an unfinished execution.
* [Termination](../../src/ShrincsGolf/Statements.lean) requires
  strictly fewer than 2^36 cycles on every input and table, even
  if the key test fails. [execute](../../src/ShrincsGolf/Riscv.lean)
  counts down **instructions** and reports cycles separately. Each
  ordinary instruction costs one or four cycles. A one-block HASH
  takes one instruction and 130 cycles.

The [test](scripts/Uniform2754WorkerThreeLogTail2752.py) starts from
the packed words. It supplies digest fixtures, leaf-builder returns
and the refusal decisions at the relevant cuts. It checks all four
counter resets, the six offer loads and callback links, all fourteen
counter increments, the return through the tree, and the handler.
All PCs here and in the companion note are hexadecimal.

| Search | Reset | Refusal increment | Subtract four | Link | Failure handler | Steps from handler to 1450 |
|---|---|---|---|---|---|---:|
| HT2 | 1c78 | 372c | 53c0 | 1c88 | 142c | 4 |
| HT1 | 1e00 | 3150 | 48bc | 1e10 | 143c | 5 |
| HT0 | 1f64 | 2bf4 | 3da8 | 1f74 | 8cd8 | 13 |
| Owner 16 | 7164 | 262c | 7bc8 | 7190 | 8ce8 | 12 |
| Owner 32 | 7164 | 262c | 83ac | 7248 | 8ce8 | 12 |
| Owner 64 | 7164 | 262c | 8c10 | 7300 | 8ce8 | 12 |

With offers remaining, refusals 1 through 13 return zero to the
offer loop. At 14 the callback returns four. In five instructions
from the subtraction the caller receives zero. Four more instructions
reach the handler. This agrees with
[Refusal](../../src/SignLogRefusal2752.lean) and
[RefusalRetry](../../src/SignLogRefusalRetry2752.lean).
For a place (a,b,c,d) put P = a + 2^9 b + 2^19 c + 2^28 d.
The respective records are d, (c,d), 2⌊P/512⌋ and 2P+1. The
first two use bitmaps. The others append to the exact log at 58200.
A repeated blocked selection consumes one scan and no paid slot.
The 26th failed payment or the last failed scan ends the run.
The 162 tests cover all six sites at each paid count and on the
last scan. Connecting the cuts on arbitrary runs still requires the
[frame invariants](FSOwnerImage2752.md).

## 2. First-pass probabilities

Index the rows from the inside out as owner, HT0, HT1, HT2. The
machine visits them in reverse order. Width selects one owner.
Use the [strict bridge](../../src/Uniform2752BridgeStrict.lean).
Its NS equals **screened** in the [census](../../src/Uniform2752ScreenCensus.lean).
Write X for NX, A for screened, K = ⌊2^24/131⌋ = 128070,
x = KA/2^144, y = KX/2^144 and q for (X−A)/X rounded up
to a multiple of 10^−7. For each fixed valid target there are K
admitted quotients and a uniform rank within each. Thus an offer
issues with probability x and refuses with probability y−x.
Conditional on matching, refusal has probability at most q.

I use the stopped-prefix correspondence in
[Local rows §§2–5](Uniform2754WorkerThreeLocalRows.md) and the
[enlarged join certificates](FSOwnerRedesign2752.md), including
packet separation, coordinate and carry validity, and the
unchanged screen. These are substantive premises. In particular
one needs the search starting at its actual frame to enumerate the
indicated draw inputs in order and issue on a valid draw, including
the last credit. Distinct ordered operands at a nonshort root make
the offer replies independent after fixing the non-draw arrays.
Before the first issue, running out of m offers or seeing fourteen
refusals has probability at most (1−x)^m + q^14. The latter term
counts the first fourteen matching draws, extending the stream if
necessary. It incurs a full retry. There is no sixfold multiplier.

Let O and N denote the shorter and longer offer counts. Use L for
old shortages and repeats, widening the repeat test to the longer
arrays in the changed rows. Put B = 2^−b.

| Row | O | N | L | b | 10^7 q |
|---|---:|---:|---|---:|---:|
| Owner | 722181 | 1150000 | 39/2^36 + 2^−79 | 19 | 3502 |
| HT0 | 898520 | 1100000 | 2^−33 + 2^−85 | 23 | 20989 |
| HT1 | 1090041 | 1090041 | 2^−38 + 2^−86 | 28 | 3424 |
| HT2 | 1328199 | 1328199 | 2^−44 + 2^−86 | 34 | 21809 |

Project to the old arrays by taking the old prefix at **every**
site. Up to the old demand, a nonshort old tree never asks for an
extra child. Induction on the alternating cursor gives the same
next value, matching pair, target and screen at each offer. This
identifies the first O draws even if the longer tree will run
short. No second-list comparison is needed for this implication.

Consequently F(O) = L + (1−x)^O + q^14 suffices for failure. For
each changed row one can instead use

    F(N) = L + (1−x)^N + q^14 + B/8192.

The new shortage event outside the old losses has mass at most
1/8192. It is determined before consulting the draw array. On it
the first O replies still have to miss, except for the already
charged refusal event. Since (1−x)^O < B this gives the last term.
On enlarged good arrays use N. The union over joins requires no
independence between shortages. Use F(O) unchanged for HT1 and HT2.

| Row | Upper F(O), units of 10^−18 | Upper F(N), same units |
|---|---:|---:|
| Owner | 1723975466909 | 1464148188 |
| HT0 | 98235093261 | 2762775577 |
| HT1 | 3208758270 | 3208758270 |
| HT2 | 39202061 | 39202061 |

## 3. Exhaustion and the mark

Fix the protected common queries and a reached history of j failed
payments. In the exact-log model every previously touched address
of an eligible visit belongs to an initial segment of the physical
order and succeeded. Its choice and carry can be replayed. A failed
one would have blocked the selection. The owner is always fresh.
For each remaining stage apply §2 conditional on the earlier choices.
This requires the retained-prefix and disjoint row premises in
[Upper inputs](Uniform2754WorkerThreeUpperInputs.md) and
[Give-up reach](Uniform2754WorkerThreeGiveUpReach2752.md). In particular
the stage bound must hold after refreshing the unprotected cells
at every ready history. Averaging over a whole independent table
again would lose the replay information.

Write α for [acceptance](../../src/Uniform2752DigestCensus.lean)
and D for lastMax. A fresh digest selects with probability between
α−jD and α. Each exclusion fixes at least d. Thus the skip and
paid-retry probabilities per scan are bounded by u and v, where

    u = 1 − (α−25D),       v = α Σ F.

For O one can replace the four rates by the larger shares from
[Retry service](RetryService2752.md), whose
sum is 313625551/171798691840000. There is no extra charge for
repeating a successful upper prefix in the failure probability.
Its physical cost does recur.

Start with n = 2^25 scans and k = 26 payments. Give both zero
edges value one. In the interior use the upper recurrence
H(n,k) = u H(n−1,k) + v H(n−1,k−1). The two terms below bound H.

    Σ_{j=0}^{k−1} binom(n,j) v^j u^(n−j)  +  (v/(1−u))^k.

The sum counts reaching the scan edge first. Allow any number of
skips before each of k retries for the second term, summing k
geometric series. This argument uses conditional upper bounds
throughout. For each mark carry the indicator of the successful
key event as the initial weight. The marked good events partition
the good-key event. Their weights sum to at most one. Both rates
are uniform in the mark, so the resulting bound holds for the
joint event with no factor for the number of marks.

| Inputs | Scan term below | Paid term below | Sum below |
|---|---:|---:|---:|
| 1−u = 1/120000, v = 10^−10 | 2^−403 | 2^−425 | 2^−403 |
| Exact floor, O shares | 2^−597 | 2^−493 | 2^−493 |
| Exact floor, N rates | 2^−597 | 2^−699 | 2^−597 |

The sums are checked directly before rounding. Even the first row
costs at most 0.002952982353 times 2^−395. The other rows use
v ≤ 24105626/10^18 and v ≤ 98704/10^18 respectively.
These are bounds for model give-up. Transferring them with
`ActualCover` fails for the reason in §5.

## 4. Physical order and the sign moment

For compression costs the upper stages have already been paid when
the owner fails. Reversing the fresh factors while leaving the old
repeat term fixed gives 101877.082998 rounded up to millionths, as
in [Owner order §5](FSOwnerOrder2752.md). This is a price for that
calculation. It is not a failure probability.

I get **65505.498629** for the [longer searches with the exact
log](FSOwnerRedesign2752.md), leaving more than 30.501371 against
65536 under the specified stage laws. Here is the calculation in
a form that keeps replayed successes visible. Use the [strict
sheet](../../src/Uniform2752StrictSheet.lean) factors z, the bridge
offer factors Sr scaled by 10^−10, and the width average Z of
z₁,z₂,z₃. Write r = 2^(16/3744996), zr = 1+29613885/10^13,
and take upward witnesses for the powers in

    D = (Z r^1250000, r^1870411, z₁₀, z₁₁).
    A = (Z Sr₀ + D₀ B₀, z₄ Sr₁ + D₁ B₁, z₅ Sr₂, z₆ Sr₃).
    f = (D₀ F₀(N), D₁ F₁(N), D₂ (B₂+q₂^14), D₃ (B₃+q₃^14)).

Here D denotes a vector of prices local to this section. The
success surcharge pays for all extra possibilities outside the
good old prefix. Start with continuation V₂₆ = 1. At level j set

    Y₋₁ = z₇,   Yᵢ = Aᵢ Yᵢ₋₁ + fᵢ Vⱼ₊₁  for i = 0,1,2,3.
    m = (36/(2160·4992·512), 6/(2160·512), 6/2160).
    Y = Y₃ + (6j/5) Σ_{i=0}^2 mᵢ Yᵢ ∏_{t=i+1}^3 Dₜ.

HT2 is now outermost. The three terms cover a shared triple,
pair or last digit with a previously paid position. Pay each
replayed success at full price. On the restricted sets replace
the width average by the maximum, which is at most 6Z/5.
Solving out the skip loop gives Vⱼ by rounding

    zr α Y / (1 − zr (1−α+αj/360))

up to a multiple of 10^−6. All denominators are positive.
The result is z₀ zr V₀. Omitting the replay sum would model a
different exclusion rule. The calculation still needs the actual
per-stage successful-cost bounds, the row law and the comparison
of executed calls with these debits.

## 5. A whole-run obstruction using only first lists

[Audit 10 §§1.3 and 3.2](VacuityAudit10_2752.md) reports
5,122,869,026 steps and 6,123,338,150 cycles in one measured
paid visit. Its full-cap figure is an extrapolation. Here is a
separate lower bound that needs neither a constant cost per
offer nor extrapolation from that fixture.

Use the independent arrays **before** conditioning on successful
supply. At a root of modulus m let s be as below. The expected
number of eligible pairs in the first s by s square is at most
s²(1/m + 2^−120). Indeed each independent low 120-bit value hits
a fixed residue with at most this probability. This uses the
actual matching field, including for HT1. By Markov the chance of
at least N matches there is at most this expectation divided by N.
In each row, adding L and, for the two changed rows, 1/8192 still
gives strictly less than one. Thus there exist full first lists
with no repeats and fewer than N matches in that square.

| Row | m | Child cap | s | Partner PC | Earlier-value PC |
|---|---:|---:|---:|---|---|
| HT2 | 90 | 10988 | 10927 | 4fc8 | 51a4 |
| HT1 | 78 | 9270 | 9216 | 44c4 | 46a0 |
| HT0 | 124 | 11800 | 11673 | 39f0 | 3b8c |
| Owner | 128 | 12250 | 12126 | 7834 / 8018 / 887c | 79ac / 8190 / 89f4 |

Consider the positive-support class with a good top root and
**pairwise distinct last coordinates** on the selected visits. All
four row regions in each new visit are fresh. The digest law gives
such choices positive mass. In each stage use the full lists just
described. Let the first N−1 offers miss their targets. The last
one issues in each upper stage. The owner uses its last credit
without issue on each retry and issues on the final visit. Each
specified decision has positive conditional probability at any
valid carry. The finite product is positive by the stopped-prefix
and distinct-input arguments in §2. No independence across a
replayed address is needed. This is an existence argument for
universal execution claims. It says very little about the measure
of unfinished runs.

The alternating order completes the s by s square before the
Nth offer. At the listed PCs each pair costs at least four
instructions (test, load, advance, branch). Each child must have
emitted s distinct values. At insertion each older unequal value
costs at least five instructions (test, load, compare, advance,
jump), with two more on a low-limb tie. This gives
4s² + 5s(s−1) per row, or 4,388,475,400 per paid body.

In addition, each of the first N−1 nonhits executes the 47 words
from the offer entry through its jump to seek, at least 57 words
through the judge's first quotient-correction branch, and at least
16 words from seek through the nonzero cursor return to scan.
For example on HT0 these ranges start at 3d20, 2648 and 3954.
The callback returns to 3d78. The next comparison at 39f0 is
outside this debit. These three ranges do not include the earlier
value tests either. This pays another 120·(4668240−4) instructions.
For cycles add 129 for each already counted one-block HASH and
130 per separate [leaf-builder call](FSOwnerImage2752.md#4-paid-path-and-actual-charge)
in the three upper trees, of which there are 570411+917683+570411.

* Each complete body takes at least 4,948,663,720 instructions and
  5,818,471,814 cycles. Twelve such bodies cost at least
  **69,821,661,768 cycles**. If the run is cut short, reaching
  the instruction cutoff itself violates strict termination.
* Thirteen retries followed by a model issue would require at
  least **69,281,292,080 instructions**. With the segment
  correspondence below, the model issues within both counters.
  The actual machine runs out of its one instruction allowance
  before returning that signature. This contradicts `ActualCover`.

The second conclusion uses agreement of the isolated stages with
their corresponding completed outcomes. The first requires just
the good first-list paths through the physical code. In particular,
assuming the proposed local path proofs succeed, a universal
whole-run room lemma for these bytes cannot also hold.

## 6. Room for a single segment

[Segments](https://github.com/bramcohen/shrincsplus-ring-golf/blob/8850cc44027742fa669053076eadd70d842f45ba/src/SignLogSegments2752.lean)
starts a new `selfRunUntil` for startup and for each isolated
search. Here is a deliberately loose bound for any reachable
frame with the layout, local control and builder invariants of
[Owner image §4](FSOwnerImage2752.md#4-paid-path-and-actual-charge).
It includes arbitrary duplicates, vetoes and full searches.
It applies separately to the base leaf and each replay.
For a nonroot frame let c be its list capacity. Set C = Σ c
over nonroot frames and P = Σ c² over **one child per sibling
pair**. Read the capacities from the initialized frames, including
the unequal depths of HT1. Let M be the offer limit, or two
root decisions for the callback-free top.

| Segment | C | P | Instruction ceiling |
|---|---:|---:|---:|
| Startup HT3 | 59570 | 59749949 | 7453492338 |
| HT2 | 101064 | 144058636 | 17081185592 |
| HT1 | 101520 | 108655362 | 13658488244 |
| HT0 | 98224 | 162441248 | 18455414336 |
| Owner 16 | 54916 | 173287348 | 18773205064 |
| Owner 32 | 56420 | 171662868 | 18651643400 |
| Owner 64 | 63620 | 171981188 | 18798257000 |

For the quadratic terms use the actual loops in
[the tree generator](../../generators/ht3_image_2752.py) and
[owner tips](../../generators/owner_image_2752.py). Count a
completed short backward loop separately and remove it from the
trace. Charge the final exit to the remaining straight-line
piece. No multiplication or division occurs in these loops.

| Removed iterations | Maximum iterations | Instructions each | Reason |
|---|---:|---:|---|
| partner nonmatch | 2P | 4 | At most one square for lazy reads and another for completion. STEP and CUR advance within each phase. |
| twins and tip_twins, unequal | 4P | 7 | At most 2c stored records per frame. Sum binom(2c,2) over frames. |
| old_pair lookup, unequal | 2P | 7 | At most c second outputs, each looking through at most c completed entries in that frame. |
| right_out nonmatch or old root skip | P | 23 | Filtered lists have length at most c. The nested cursors visit each pair once. |

This totals at most 73P. Even allowing eleven words instead of
seven on each unequal twin iteration gives 89P. A lookup finding
its key, an equal twin and a matched pair returning a value
are all charged below. The second-list bound uses the cap on
**all** uses, including pointer reuse, before filtering. The
top has no old-root skip check and needs only eight words in the
last row. Thus its tighter total is 58P.

Here is a count of the remaining backward transfers after treating
external calls as fall-through, charging the callees separately.
Each line bounds a number of transfers.

| Transfers | Allowance |
|---|---:|
| Frame initialization, including the owner bands | C |
| Descent to a child, including the unfinished stack at first full | 2C |
| Advance past a supplying entry and batch_draw back to have | 4C |
| First saves returning to resume or seek, plus entry to batch | 2C+1 |
| Tip pointer copies and second-list misses returning to matched | 2C |
| Completed uses back to right_out and advancing the left cursor | 2C |
| Filtering and moving to the preceding heap frame | 3C |
| Offer continuation or top restart | M+1 |

For descent, every returned request contributes a different first
entry. Outstanding requests form one stack of depth at most the
number of frames. During completion the two children are already
complete. A move past a supplying entry consumes it, and each
batch draw either starts such a move or exits that frame. A
nonroot second-list match uses one output slot, even when it
reuses a pointer. Filtering visits each such slot once. Reverse
heap order visits a frame at most once for completion and once for
combination. No step restores credit. These counts leave at most
24C+M+4 forward pieces, including the initial and final fragments.
Each fits the tree's static span of at most 640 words, with
leaf building, menu generation and the judge called separately.

The non-hit judge fits 256 instructions. At most fourteen hits
enter the two half decoders, with 65536 extra instructions each.
The [bounded proposal §3](Uniform2754WorkerThreeLogCap2752.md)
gives the ranges for this charge, the paths, HT builders, menu
and packer. Those bounds use unchanged routines. For any one
segment, 10^9 instructions cover the remaining fixed work,
including all owner menu calls. Hence a convenient ceiling is

    90P + 16384C + 1024M + 1100000000.

The largest leaves **49,921,219,736** instructions before 2^36.
This also leaves room for the final stop test. The gap between
these segment bounds and §5 comes from restarting fuel.

## 7. Check

From the repository root, with assertions enabled, run

    python3.11 -IB docs/reduction/scripts/Uniform2754WorkerThreeLogTail2752.py

The checker extracts the bridge, census, strict sheet and machine
words. For nonnegative powers it reads exponent bits left to right,
squares and conditionally multiplies, rounding up to a multiple of
2^−1024 after each bit. All ceiling decisions use integer or
rational comparisons. The output includes both prices, per-row and
exhaustion bounds, frame sums and the two whole-run lower bounds.
The local interpreter checks slices of code. The lifting from
those slices to arbitrary calls, prefix support and path invariants
is a paper argument, with the premises stated above.
