# O3 · Proof plan for the shared late calculation

Use the [shared suffix](LateDirectShared.md) with no stored pages. Fix
n = i.val + 1, 7 ≤ n ≤ 28 and u = Event.width k. The following statements
are in dependency order. A plan entry does not imply that a proof exists.

1. **LateDirectFresh.** For `Width u`, `Width v`, u ≤ v and 2 ≤ b,
   `startRate v b ≤ startRate u b`. Also `starts v b = starts u b`.
2. **LateDirectBranch.** For a common nonnegative gain H and 2 ≤ b,
   `branch u b n h L H / scale u b n 1 ≤ branch 16 b n h R H / scale 16 b n 1`
   in ℚ, when the normalized lists are ordered by `Below` and have length
   at most n. Apply to `Sat.rates` and `Packed.pool` with the same arguments.
   Use `leftCut` and `rightCut` before comparison, so a difference of
   upper bounds never stands in for the pooled suffix.
3. **LateDirectStep.** For valid states and common deck A, invoice I and
   successor Q, `Sat.advance u b n A I Q ≤ Sat.advance 16 b n A I Q`
   pointwise for b ≥ 2. Derive the integer inequality by clearing the
   two positive denominators. Separately show that the width-16 deck
   satisfies `Agrees A 28 u b` there, using the common starting slot.
4. **LateDirectInputs.** For blocks 8–10 the four-date invoice of
   [the replay](Uniform2754WorkerThreeLate.md#2-a-choice-of-invoices)
   satisfies `Sat.Invoices n (satSheet u n) I` for each width. Show the
   computed rates agree with the deck and the computed invoices bound I.
   These require proofs about the input calculations themselves.
5. **LateDirectPage.** Compute the next column from the packed dot products
   of the previous one, adding one unit after upward rounding. A successful
   row lookup returns a value at least `Sat.advance` on that state if each
   positive successor has a valid upper value. Missing such a key fails.
   Prove this by splitting at the cut, recovering the column sums with
   checked carry bounds and applying `Sat.roundLE`.
6. **LateDirectRun.** Compute blocks 10 down through 2 once, then 1 and 0
   separately for each width. If `check n u N = true`, backward induction
   using steps 3–5 gives `Sat.result u n A I ≤ N`. At the last step use
   the binomial weights of `Sat.result`. Evaluate checks for the 66 original
   numerators using kernel reduction in bounded batches.
7. **LateDirectHigh.** Apply `Census.satDirect` with this A, I and
   `N = directNumerator k i`. Unfold `satUnit`, `acrossDates` and
   `directFee` to get exactly `∀ k i, 7 ≤ i.val+1 → acrossDates direct k i
   ≤ directFee k i (directNumerator k i)`, the high premise of
   [weightedDirect](../../src/Uniform2754ChainLateProofDpDirectBound.lean).

## Reuse within a page

In a fixed load and block the continuation vector depends on a = h+d
and the four outputs of `carry`. A column product additionally depends
on the incoming bit, h and e (l = d−e). Cache on these arguments before
multiplying by the state-specific triangle weights. This is an equality,
so the 8,201 ppm margin is preserved. The count includes zero weights.

[Exact counts](scripts/late_direct_reuse.py) across the 176 load/block
pairs for n = 7,…,28 and b = 2,…,9 give 1,209,546 fine rows, 141,059
successor vectors and 730,582 groups (one per incoming bit, active count,
degree and carry at a fixed load and block). Summing d+1 over groups
instead of over row terms gives 1,857,386 rather than 55,634,220 column
products. Only the column contraction has this saving. Multiplication by
the triangle weights and summation still occur per row.

## Timing the second contraction

Pack the d+1 cached gains in descending e and the d+1 triangle weights
in ascending e, using 512-bit lanes in the probe. Read lane d of the
product. The sum of all weights times the largest gain bounds every
coefficient, so checking it is below 2^512 excludes carries. The lane
width in a general checker needs a bound or a checked fallback.

[Generate the timing input](scripts/late_direct_cached.py) with an
existing output directory as the argument. [Hashes](scripts/late_direct_cached.sha256)
cover the data and check modules. At n = 18 and b = 5, 256 evenly spaced
fine rows took 190 ms of kernel type checking. The data and check modules
took 10.31 and 3.66 seconds wall time respectively, peak 581 MiB,
no private imports and no axioms in the check. This measures only the
arithmetic after reading the cache.

At this rate the second contraction for 1,209,546 fine rows costs about
898 seconds. Pricing the 1,857,386 distinct gains at the earlier average
time per product (2.164 h / 55,634,220) adds about 260 seconds, or about
19 minutes combined. This extrapolates across different degrees and
widths and assigns the entire earlier arithmetic time to the first
contraction. It is not a time bound. The 8,201 ppm margin is unchanged.
Rate and invoice computation, pool rows, packing, indexing, cache
construction and the linkage proofs remain outside this estimate.

## Comparing the eleven steps

[LateDirectPageOrder](../../src/LateDirectPageOrder.lean) compares successor
pages on all states whose component counts sum to at most n. A branch
of degree d is zero beyond the length of its list. Hence for a fine row
h+x+d ≤ n, and every output count s ≤ h+d gives a shifted window in
the same domain. The pooled cutoff is handled as a suffix sum. This
proves monotonicity of the rounded step in its continuation.

[LateDirectSharedRun](../../src/LateDirectSharedRun.lean) uses this
order to reduce the original result bound to a column X at each block.
The premise `SharedUpper` checks every valid state. For a sparse checker
one can fill missing entries by applying the shared step to the completed successor if the
stored row proof accounts for each successor of positive weight. The
opening needs only the n+1 initial windows. Neither deck agreement nor
invoice validity follows from the opening inequality.

[LateDirectSparse](../../src/LateDirectSparse.lean) formalizes the extension
step. Each stored row must bound the shared step for **every** successor
page agreeing with the stored entries. Complete the columns backwards,
using the shared step on completed successors wherever a bound is absent.
The root calculation then uses the supplied initial windows. A concrete
checker still needs to prove the local row condition.

[LateDirectCached](../../src/LateDirectCached.lean) extracts the middle
digit for a triangle row and bounds `batchRow` from the cached gains
and a carry check. [LateDirectCaps](../../src/LateDirectCaps.lean)
states the target at the shared operator as `SharedCaps`. Its assembly
theorem takes a shared deck proof, one local bound for every block
2–10 of each load, opening bounds for blocks 0 and 1 at each width,
and the opening totals. It does not evaluate these premises.

## Using the fixed radix through block 10

The packed prefix evaluator uses digits of 544 bits. To keep the same
evaluator at the last three blocks, retain the two band populations
e and l instead of replacing them both by 28. With M = 2025 the
per-draw bound is R = 128 M. A requested slot of a band of size n
costs at most n² · 128 M · (16 M + 64 M) = (5 n²/8) R².
Charge ceil(5 n²/8) in addition to the two ordinary powers of R.
A missing slot costs 2. Charging 4 instead covers the special
factor 4 for the empty mask since 4 · 2⁴ ≤ 4⁴.

Write A(n) = ceil(5 n²/8) + 4. Summing over the three free bits
and relaxing the fixed incoming bit bounds the channel at one by
M · (A(e) A(l))² · R²⁸. By monotonicity it suffices to check the
29 pairs e+l = 28. The maximum product is 16,129 at e = l = 14.
Even rounding this to 16,384 gives a 543-bit bound. This supplies
the digit premise for both truncation and extraction in every block.

## Reference calculation

Before optimizing the cache, reduce the row to a recursive natural
sum. Skip a product when its coefficient vanishes, so evaluation of a
root only requests its reachable continuations. For positive weights,
replace the deck call by the fixed-radix packet. The length invariant
and `sameBranch` justify the replacement for every contributing split.
A pooled suffix can be evaluated directly by masking out degrees below
the cut before the sum. With this change the row has exactly the two
ceilings of the original recurrence. The replay rounds up by one extra
unit after each row, which also gives an upper estimate for this version
by monotonicity. The reference version does not assume a carry bound or
any particular cache layout.

## Terminal invoices

At each of the last three blocks sum the four dated sheet entries
before comparing alternatives. The pooled entry for a detailed window
uses r = x+y+z. This is admissible because k+x+y+z ≤ n. The detailed
alternative is available only at age 3, k ≤ 3, x ≤ 5 and k+r ≤ 8.
Choose it when it costs at most the pooled sum. The pool itself uses
r = n-k. These rules match the Python invoice book. They preserve
the invoice requirement if the dated sums are upper bounds.

For a single date use the triangle above with the terminal rate table
and its tail prices. Restrict to k+e+l ≤ n by the branch identity.
Within a split sum over both flags and all 29 output degrees, with
zero rate suppressing the price lookup. This gives the two entries of
the terminal page for the given table and prices.

## Reusing equal calls

To expose the reuse counted above, first evaluate a natural argument
by cases before passing it to a repeated call. Both constructors return
the original argument. For degree j let d be the new depth and set
v = shift(n, age, w, j, 0, 0, d). The actual successor has components
(s, j−s, v.y, v.z, raise(a), v.ty, v.tz). This follows separately
at depths 1, 2 and 3. Thus the dot product only needs the previous
window through k, d, v.y, v.z, v.ty and v.tz. Extract a rate by shifts
and masks at 15,776 and 544 bits. These substitutions preserve the
reference sums exactly. Whether the kernel benefits from the common
arguments must still be measured.

The rate bank has six families. Block 0 has a common starting slot
for all widths. Block 1 has three different starting slots. The
remaining blocks share a starting slot, with a single alphabet, height
and radix on each of 2–7 and 8–10. Equality of these four inputs gives
equality of both the word histogram and the joint rank counts, then
of the two nested sums, hence of the packed rates before extraction.

## Obligations from the [independent review](LateDirectReferee.md)

### 1. Full late ledger

One µG costs 2²⁰ ticks. The cap is 1,144 µG, or 1,199,570,944 ticks.
Use [pooled_split](../../src/Uniform2754ChainLateProofDpPooled.lean)
to keep all components in the same units. The two columns are alternative
budgets for the same late term.

| Charge in ticks | Shared openings | Original N |
|---|---:|---:|
| High direct, loads 7–28 | 652,781,403 | 707,275,168 |
| Low direct | 16,334,585 | 16,334,585 |
| All direct | 669,115,988 | 723,609,753 |
| Projected | 89,609,654 | 89,609,654 |
| Incomplete | 384,789,314 | 384,789,314 |
| **Late total** | **1,143,514,956** | **1,198,008,721** |
| Remaining | 56,055,988 | 1,562,223 |

The totals rounded up to 0.001 µG are **1,090.541** and **1,142.511**.
The [ledger check](scripts/late_direct_referee.py) reproduces these tick
totals. For the original N use the 66 comparisons in `weightedDirect`,
then [weightedLate](../../src/Uniform2754ChainLateProofDpWeightedClose.lean).
The smaller budget requires using the individual shared opening numerators
in `satDirect`, certifying their 66 tick ceilings, combining with the low
rows by `pooled_le`, and using `weightedLateAt` with D = 669,115,988.
An opening inequality against N alone earns only the right column.
Both columns still require the low and incomplete proofs.

### 2. Connecting inputs to the defining equations

[LateDirectRateBound](../../src/LateDirectRateBound.lean) and
[LateDirectRate](../../src/LateDirectRate.lean) take the signed packed
calculation through `Box.eval_eq`, `Fold.eval_raw`, truncation and
`read_fixed` to `fetch` and `applyPacked`. The reference pooled operator
uses these exact splits too. An optimized pooled rate must equal
`Sparse.Blend.combine` by `Gather.combined` and use `poolRowsSum` before
taking the difference of prefixes.

[Prices.verified](../../src/LateDirectInputs.lean) is parametric in the
four terminal rate tables and the detailed and pooled prices. Instantiate
them with `Ending.sliced`, `Ending.Invoice.ready` and `readyPool` at N = n.
The bridge to `Census.satSheet` must unfold the date, block, selection
threshold and two projections of `Ending.page`. This route uses the
defining fourth rate and level ceilings directly. Any separate numerical
replacement needs an identity or a proved upper bound, including the
fourth-position recombination and each level ceiling. The Python equality
test between the two fourth-rate paths cannot discharge these Lean goals.
[book_ok](../../src/LateDirectInvoice.lean) permits upper bounds on sums
of four dates, with a single choice of detailed or pooled presentation.

### 3. Reachability and missing entries

[Numeric.opening](../../src/LateDirectCheck.lean) asks only for false,
age 3 and origin h at block zero, for every h ≤ n. The reference uses
the actual pooled prefix difference on arbitrary states. At an opening
the cut n+1 makes the pooled suffix empty. The zero old weight suppresses
positive degrees at those roots. No proof about other block-zero pool
states may rely on the replay's shortcut.

The reference uses total functions, with multiplication skipped only
for a zero factor. The count invariant in `PageBelow` suffices. At a
positive split the list length gives k+d+x ≤ n. Shift preserves the
count invariant, resets y at age 1 and introduces only tags 0 and 2
from a valid root. [Reuse.gain_eq](../../src/LateDirectMemo.lean)
and `column_eq` prove the smaller argument list gives the same values.
A stored version must separate block, kind, load and both opening widths,
and prove `SparseBound.Valid` for arbitrary completions of the next column.
This covers both uses of the pool and rules out silently reading zero for
a missing positive continuation.

### 4. Kernel checks and aggregate gates

[Numeric.triangle_eq](../../src/LateDirectEval.lean) reads the defining
packed weights. Its individual natural products do not require a 512-bit
lane assumption. An accelerated version using `batchRow_le_cached` must
check the full gain bound and the cap times the sum of weights at each
row, falling back to the reference product on failure. Any alternate
weight packing also needs an extraction proof. Sampled rows cannot
provide universal lane bounds.

The remaining build must include the 66 high comparisons, low whole-cell
totals, generated DirectFees and SharedRows, and the incomplete-ticket
proof together. Record the size, peak memory and time for that aggregate
against 32 MiB, 24 GiB and 10 hours. Isolated timings exclude some
inputs and dependencies. They establish none of the three aggregate gates.

## Short fine rates

Outside the first block the retained rows use k+e+l ≤ 10. The rate is
unchanged by stopping the degree matrix at 10−e−l since extraction at k
depends only on its own coefficient. At this cutoff a reservation weighs
at most ceil(5·10²/8) = 63. Replace this by 64, bound each line by four
times its unrestricted charge, and sum over all 16 masks. This gives

    16 · 4 · 2025 · 64⁴ · 259200¹⁰ < 2²²⁴.

A base of 2²²⁴ with 11 digits per degree therefore suffices, even in
the last alphabet. The first block still uses the long matrix at loads
above ten. The pooled calculation is independent of this truncation.

### Shared sums for the short matrix

The four timing probes in [the cache note](LateDirectRateCache.md)
favor sharing the signed sums at the shorter radix. Specialize the
RateBox and RateFold identities to degree ten. First split each axis
at its alphabet cap and sum the two constant signs separately. Expand
the geometric factor with ratio 2²⁴⁶⁴ times the center. This computes
all coefficients through degree 10−e in a single signed sum. After
the signs cancel, the matrix is natural. Reduction modulo
(2²⁴⁶⁴)^(11−e−l) discards the excess degrees since the retained
coefficients fit by the bound above. The two shifts and masks now
agree with the short matrix reader, hence with the original rate.
