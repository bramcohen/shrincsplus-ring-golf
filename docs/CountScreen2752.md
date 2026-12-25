# Hypertree ranks and the 2,752-byte count screen

This is the [§1.3a](CHECKLIST.md) follow-up [requested in #57](https://github.com/bramcohen/shrincsplus-ring-golf/pull/57#issuecomment-8055174668).
The inputs are the sums 435, 396, 434, 397, with the digit widths and folding schedule
of the [earlier count](CountScreen2753.md). HT1 keeps 992 leaves. Leaf counts and the
widths of intermediate search lists do not enter the digit count or the unranker.

## Rank counts

[Uniform2752ScreenCensus.lean](../src/Uniform2752ScreenCensus.lean) defines `newV`,
`newNX`, `newNS` and `newCT`. Every valid word has a rank in `[0, newNX)`.
Covering words visit each required pair. The 2,753 signer and verifier use
this wider set. The strict count used in the candidate cost models also
requires at most two zero starts. The candidate signer still needs to be
linked to the rule it implements.

| Layer | Sum | All words, newNX | Covering, newNS | Screened |
|---|---:|---:|---:|---:|
| HT0 | 435 | 3200990800998976256042389329134010 | 3200914182898625213661543311174583 | 3199870010607987969621066592200204 |
| HT1 | 396 | 3133848225165727269093951078903182 | 3133767108444647209476361534146873 | 3127270784207558939199338161207618 |
| HT2 | 434 | 3125430406857011707020086152918290 | 3125354490480436377892997946621546 | 3124360516055023266339040816760370 |
| HT3 | 397 | 3148529139868753445447607718517575 | 3148449763139801128391180769370194 | 3141662660077027915844630148661146 |

HT0 moves from sum 436 to 435. Its rank count agrees with the older
[`N_HTX 0`](../src/Alias29JointWord.lean#L15), and the largest carry count
rises from 53,125 to 54,398. HT3's first digit is below 42, so 41 starts
that chain at zero. The other 21 digits are below 43.

## Coverage after decoding

[CoverageWords](../src/CoverageWords.lean) checks all required pairs in
one 64-bit accumulator. For each absorbing digit x, lane p has value
`16 - min(cap p, 15) + min(x, 10)`. All reachable first visits occur
by step ten. The unreachable threshold is the row width, above every
valid digit. Each lane fits five bits and bit four is set exactly on a
hit. OR the nine words, then test nine flag bits on HT0 and HT2 or ten
on HT1 and HT3. [CoverageDraw](../src/CoverageDraw.lean) proves equality
with the covering test and, with a separate word counter for zero starts,
the strict test on every 256-bit answer and every carry request. This
uses the decoder's validity guarantee.

[CoverageCode](../src/CoverageCode.lean) and
[CoverageRun](../src/CoverageRun.lean) check a reference RV64 implementation
of the covering test. At entry x10 addresses the broadcast constant, the
required mask and nine adjusted table words. The two layer parities need
two such rows of 88 bytes each. x11 addresses the nine absorbing digits
in order, one per word. The table includes ten copies of the broadcast
constant in each bias so only the negative part of `x - 10` is needed
inside the loop. The code returns 0 or 1 in x12 after 116 instructions
and 143 ordinary cycles, with no HASH. This includes RET and excludes the
call, table selection and preparation of the digit array. The image still
has to supply the code and readable words. The [examples](../src/CoverageExample.lean)
check both outputs. A valid HT3 word can miss just pair 5 after nine steps
of the last chain. Ten steps cover it.

## What the decoder proves

[RankCount](../src/Uniform2752RankCount.lean) partitions bounded words by
first digit and by the sum of the left half. [Unrank](../src/Uniform2752Unrank.lean)
follows the split order in [`unrankWots`](../src/Alias29JointWord.lean#L37-L57).
It puts the odd digit on the left, scans left sums in increasing order, then
divides the residual rank by the number of right words. The quotient and
remainder select the two halves, each decoded in increasing digit order.
An empty block consumes no rank. The selected block always has a positive
right count. Each digit uses its own width.

For any layer `l < 4` and `i < newNX l`, `unrank_ok` proves every digit
is within its local width, the sum is `newV l`, and encoding returns `i`.
Conversely, `rank_ok` recovers every valid word. `unrank_bij` supplies the
bijection that the earlier search bound took as an input.

[WordScan](../src/Uniform2752UnrankWords.lean) builds 64-bit suffix count
tables for sums 0 through 435. Fixing the sum of at most eleven digits
leaves at most ten free digits, so each count is at most `54^10 < 2^58`.
The [split scan](../src/Uniform2752UnrankSplit.lean) compares the rank
against 128-bit products for sums 0 through `V-1`, leaving `V` as the
final bucket. The right count is positive even on this last path. A
64-step division brings down one bit at a time, keeping the quotient
and partial remainder in separate 64-bit words.

[VerificationUnrank](../src/VerificationUnrank.lean) recovers `V` from
`x6 = 8V` and applies the OR-with-40 clip test to the first digit.
`decode_eq` identifies the resulting digits with `unrank` for every
rank below `newNX`. The image proof still has to check the code, table
layout, register contents and cycle costs.

## From a 256-bit answer to a word

[Uniform2752DrawDiv.lean](../src/Uniform2752DrawDiv.lean) reads the low
144 bits from two complete 64-bit words and the low 16 bits of a third.
For that value `x`, use `n = newNX l` and the [reciprocal scale](../src/Alias29JointWord.lean#L16)
with the candidate modulus. The high half of the 64-by-64 product
`(x >> 80) * floor(2^175 / n)`, shifted right by another 31 bits, gives
either `floor(x / n)` or one less. Subtracting the estimated multiple and
correcting once gives the exact quotient and remainder without wraparound,
even in the rejected tail.

[Uniform2752Draw.lean](../src/Uniform2752Draw.lean) rejects quotients at or
above `128070 * newCT l`. For smaller quotients, the carry is the quotient
modulo `newCT l` and the rank is `x % n`. They fit in 16 and 112 bits.
`decode_pack` and `readback` prove both directions for all valid words
and copies. `offer_iff` and `selected_iff` identify the executable tests
with the two draw sets used below.

Given the corrected quotient and rank in registers,
[CarryGate2752.lean](../src/CarryGate2752.lean) proves that the fall-through
PC is exactly the unscreened offer decision.
[Five instructions](../src/CarryGateConstants.lean) load the two factors
and form the 33-bit threshold in eight ordinary cycles.
[The gate](../src/CarryGateBranch.lean) uses BGEU to skip REMU and BNE at
or above the threshold. Including setup, this costs six steps and nine
cycles on the rejected tail, eight steps and fourteen cycles otherwise.
The carry comparison uses the full request register.
[An encoded HT1 example](../src/CarryGateExample.lean) checks the boundary
and a request matching only in its low 16 bits. These counts assume the
stated fetches. They exclude division of the draw, unranking and screening.

For a fixed valid carry and either word test,
[Uniform2752DrawCount.lean](../src/Uniform2752DrawCount.lean) counts
`2^112 * 128070 * accepted words` full answers. The factor `2^112` counts
the unused high bits. This is a single-answer result. The image still
needs to implement the decoder, and the independent-draw model needs
justification for the actual sequence of queries.

## Search bounds

[Uniform2752Search.lean](../src/Uniform2752Search.lean) counts uniform
144-bit draws for each allowed carry. `search_bound` adds the shortage
allowance, the probability that every independent offer misses the screened
set and the probability that 14 independent carry-matched draws all miss it.

[Uniform2752SearchScan.lean](../src/Uniform2752SearchScan.lean) uses one tape
of fresh uniform draws. Every draw spends one offer. A carry mismatch or
a draw outside the cutoff skips the screen. A matching draw either passes
or spends one rejection slot. If a draw matches with probability `b > 0`
and passes with probability `a`, the exhaustion probability satisfies

```text
F(n+1, k+1) = (1-b) F(n, k+1) + (b-a) F(n, k)
F(n, 0) = F(0, k) = 1
F(n, k) ≤ (1-a)^n + ((b-a)/b)^k
```

[Uniform2752SearchStage.lean](../src/Uniform2752SearchStage.lean) identifies
the powers with the two miss fractions for the screened set. With the
listed offer limits and 14 rejection slots, `offer_bound` bounds exhaustion
plus the shortage allowance by the amount in the final column.
Accepting all covering words can only reduce exhaustion on each tape,
so `wide_bound` uses the same upper bound.

| Layer | Offers | Carries, newCT | Multiplier numerator over 10¹⁰ | Stage upper bound |
|---|---:|---:|---:|---:|
| HT0 | 722181 | 54398 | 11921100467 | 0.9039 × 2⁻¹⁹ |
| HT1 | 898520 | 55563 | 11974504509 | 0.8241 × 2⁻²³ |
| HT2 | 1090041 | 55713 | 11976707271 | 0.8614 × 2⁻²⁸ |
| HT3 | 1328199 | 55304 | 11963683173 | 0.6735 × 2⁻³⁴ |

[Uniform2752SearchRows.lean](../src/Uniform2752SearchRows.lean) identifies the
two [stage rows](../src/Uniform2752Bridge.lean) with the census. `strict_eq`
uses the screened count and `wide_eq` uses the covering count. Each identity
includes all six fields, with `Q` and `SR` rounded up for that row. Every
layer has strictly more covering words (`selected_ssubset`).

For every allowed carry, `search_eq_stage` proves that the sum in
`search_bound` is exactly the strict stage cost before casting to the reals.
The bounds differ. On each layer, `wide_lt_strict`, `strict_bound` and
`budgets` give

```text
wide cost < strict cost ≤ table bound < 2⁻ᴮ < wide rate < strict rate < pL
```

Thus `stage_of_search` recovers the strict stage inequality from the decoder
proof alone. The two calculations round only to certify an upper bound.
`search_bound` starts from the exact miss fraction. The bridge first rounds
it up to a multiple of 2⁻⁶⁴. Both now use `powUpper`, rounding each recursive
step up to a multiple of 2⁻⁸⁰.

The offers follow [the public stage inputs](../src/Uniform2753Bridge.lean#L14).
The last three also equal the output sizes of [HT0](../src/Uniform2752CapsHT0.lean#L15),
[HT1](../src/Uniform2752CapsHT1.lean#L15) and [HT2](../src/Uniform2752CapsHT2.lean#L15)
at depth zero. The revised list widths enter the proof of the shortage
allowance. The table uses [the prior numeric allowances](../src/Uniform2753ScreenRates.lean).
The [lower-tree join proof](JoinTails2752.md) now supplies the match-count
part for fixed disjoint child sets on fresh draws of at least 119 bits.
The actual layout and draw correspondence, the separate 2⁻⁸⁶ allowance
and the full signing budget remain open.

## Retry probability at one history

Fix the previous failures and average over a uniform 256-bit message
answer and a fresh visit sample. Let `A` be the chance that the selector
returns a place and `U` the chance it returns one with a reused suffix.
[FreshRetry2752.lean](../src/FreshRetry2752.lean) proves

```text
Pr[retry] ≤ A · sumShare + U
sumShare = 0.9039 · 2⁻¹⁹ + 0.8241 · 2⁻²³ + 0.8614 · 2⁻²⁸ + 0.6735 · 2⁻³⁴
```

A skipped digest costs zero. We allow every reused suffix to fail. For a
fresh selection, a failure must be covered by one of the four stages in
[FreshRetryRows.lean](../src/FreshRetryRows.lean). Each stage splits the
common sample into a prefix and a table. The prefix can choose the offer
addresses, distinct within that scan. The initial state may also read
outside those addresses. The carry and screen must be chosen before each
answer. Stages can overlap, and shortages can depend on scan answers.

The first stage needs its shortage bound. `owner_loss` accepts any of the
three owner widths with a collision allowance of 2⁻⁸⁰. The last three
need [join covers](JoinTails2752.md), including the 2⁻⁸⁷ remainder and the
separate 2⁻⁸⁶ allowance. Top-tree key generation is charged separately.

For the 197-copy selector (K = 5713), `retry_le` takes two digest bounds
as inputs, `A ≤ 1320465 / 10¹¹` and `U ≤ j · 683 / 10¹⁶` after `j` failures.
The resulting upper bound is 2.4106 × 10⁻¹¹ at zero and at most
2.5814 × 10⁻¹¹ for every `j < 26`. Both screens satisfy this same bound.

[FreshRetryFrame.lean](../src/FreshRetryFrame.lean) gives the rational
indicator bound `frame_le` and the local mean of `retried` at most
26 / 10¹² for `Loop.step`. The current salt query must read the sampled
digest. Applying this to the signer still needs the selector bounds,
the visit covers for its actual reads and a lawful refresh at each
reachable history. The estimate averages over fresh answers and gives
no guarantee for every fixed outside hash.

## Exponential cost of one search

Fix the layer and requested carry. Draw independent uniform 144-bit offers.
Each costs one compression block. Stop at the first accepted word, the
offer limit in the table or the 14th matched rejection, whichever comes
first. The final offer is charged. Other carries and out-of-range offers
use no rejection slot.

For the signing rate `r = 2^(16/3744996)`, the price of a search is
`E[r^blocks]`. On the same tape the wide screen never charges more offers
than the strict screen. [OfferScreens2752.lean](../src/OfferScreens2752.lean)
proves this for any rejection limit and bounds both prices by their
respective `SR / 10^10` in `with_slots`.

How much extra work could the wide screen afford? With the 14-slot limit,
[surcharge_iff](../src/OfferAllowance2752.lean) compares the two finite
expectations directly. The table gives the largest flat surcharge that
keeps the wide price strictly lower. Charge it once per whole wide search,
including when either limit is reached. One more block reverses the ordering.

| Count-screen row | Offer limit | Extra blocks per wide search |
|---|---:|---:|
| 0 | 722181 | 21 |
| 1 | 898520 | 138 |
| 2 | 1090041 | 21 |
| 3 | 1328199 | 142 |

For hit probability `p`, offer limit `n` and `q = r(1-p)`,
[price_identity](../src/OfferMoment.lean) gives the price without a
rejection limit as `(r·p - qⁿ·(r-1)) / (1-q)` when `q ≠ 1`. The finite
correction matters here. [slot_gap](../src/OfferSlots.lean) and the
checked `Guard` inequalities bound the decrease from the rejection limit
by `(1/100)^14`. The comparison bounds the real rate on both sides and
rounds the powers outward, using the reciprocal for lower bounds.

These numbers describe offer costs alone. Applying them to the signer
still requires a link to the image's draws, stopping rules, and actual
block charges. Work after acceptance or exhaustion may differ by screen.

## Pricing strict searches on issued draws

An unconditional bound on the cost of one search need not survive
selection of the draws that issue a signature. For one layer let
`W = 1{issue} · r^prior`, where `prior` is all non-offer work and the
offers already accounted for. The factor needed for this layer is

```text
E[W · r^offers] ≤ E[W] · SR / 10^10.
```

[IssuedOfferMoment.lean](../src/IssuedOfferMoment.lean) proves the bound
for a nonnegative reward of the first accepted answer, zero on exhaustion.
The reward may use both counters just before acceptance. Its mean over
passing answers must stay flat or decrease as offers or rejection slots
are consumed. An arbitrary function of the accepted answer alone qualifies.
Under this condition the next draw's weighted chance of passing is at
least its ordinary chance whenever the remaining weight is positive.
The proof uses a product inequality that also covers zero weight.

[IssuedOfferStrict.lean](../src/IssuedOfferStrict.lean) applies this to
the full 256-bit decoder with a fixed valid carry. For each of the four
layers, [`ScanLaw`](../src/IssuedOfferPrices.lean) asks for a representation
of the signing draw by a context fixing that carry, a fresh uniform tape
and auxiliary randomness. After averaging the auxiliary randomness,
`W` must equal such a reward on each tape. The issue charge for the
search may be at most one block per visited offer, including the last.
`issue_price_of_scans` multiplies the four factors into the base issue
quote. These sampling, reward and charge conditions and the base quote
remain to be proved for the signer.

[An example](../src/IssuedOfferExample.lean) assigns one extra block
to searches finishing before the offer limit. The weighted test passes
on every layer. Grouping by prior cost as in [`OnIssued`](../src/RetryOfferPrices.lean)
isolates final-offer successes in the zero-cost group. That group has
positive probability and costs more than the factor allows. The extra
block illustrates the difference between the tests.

## Checking a parameter change

Run the independent script before changing Lean. It tracks visited pairs
directly, caps start counts at three, and computes all suffix counts in a
second dynamic program. It checks both endpoints of every nonempty split
block. The stage arithmetic uses exact fractions and rounds upward at each
squaring.

```sh
python3 tools/check_hypertree_2752.py --sums 435 396 434 397 --offers 722181 898520 1090041 1328199
python3 tools/check_hypertree_2752.py --check
lake build +Uniform2752SearchRows +OfferAllowance2752
```

The first command accepts trial parameters. The second compares the default
results with the four literal `Data` rows. The Lean proofs use `decide +kernel`
only for the finite checks below and for elementary numeric side conditions.

| Check | What must hold |
|---|---|
| `geometry`, inherited `firstVisits` | The four sums, lengths and widths agree with the table. Each pair threshold gives the first visit of its chain, or that chain never visits it. The thresholds do not depend on the sum. |
| `checked` | The sum and total widths are below 1,200, the width product is below 2¹²⁸ and all three computed counts match each row. |
| `sr_order`, `Offers.Bounds.checked` | Both rows use the same cap, wide has smaller `SR`, and interval bounds prove the stated crossover with the two stopping limits. |
| `checks` | Counts are positive and ordered. The carry count is maximal for 131 × 2¹²⁰ and the draw intervals fit below 2¹⁴⁴. The multiplier denominator is positive and the numerator rounds up tightly. The miss rate is nonnegative, offers fit in 21 bits, and the rounded stage bound is within the stated share and hence its allowance. |

For different sums, use `row l s` and supply `Census` and `Checks` for the
new data to `search_bound_of_checks`. The counting identities and both
directions of the codec proof are parametric. No enumeration of ranks or
assumption of decoder correctness is needed.
