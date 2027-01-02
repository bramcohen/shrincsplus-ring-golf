# Changing the eight sweep endpoints

Take the sweep of HeavyTrades2752 at b2173cee2 and replace its
endpoint list by (1,2,3,4,5,8,13,29). This is a uniform list for
all 78 rows. Recompute the masks, including all predecessor
choices. No assumption on the effect of dropping 20 is necessary.
This change has no effect on the separate load 29 calculation.

## Certificate interface

In the namespace and opens of Uniform2752LargeCut use the following
implication with T the chosen row ceilings and B the total.

```lean
theorem sweep_sum_of_rows (T : Fin 3 → ℕ → ℚ) (B : ℚ)
    (rows : ∀ k i, i ∈ range 98 → live k i → 46 ≤ i + 1 →
      2^20 * 10^6 * weightW k (i+1) * unionProb k (i+1) ≤ T k (i+1))
    (sumT : ∑ k : Fin 3, ∑ i ∈ range 98,
      (if live k i ∧ 46 ≤ i + 1 then T k (i+1) else 0) ≤ B) :
    ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ 46 ≤ i + 1 then
      2^20 * 10^6 * weightW k (i+1) * unionProb k (i+1) else 0) ≤ B
```

Apply transitivity with sumT and sum_le_sum twice. Split the shared
guard. Its true branch is rows at the two conjuncts and the range
membership. Its false branch is reflexivity. This supplies hs of
large_rows without retaining any old per-width cap.

For rows, in the existing sweep proof keep all guard, permanent
block and spill bounds. Partition surviving histories by the first
selected endpoint covering the maximum exit count in the first
nine blocks, with the existing initial correction at width 16.
Terminal 29 still covers them. At a selected e following p bound
the difference class under the tariff for e. Use the upward value
at e minus the downward value at p under that same tariff. For
the first class subtract zero, so zero exits stay covered. The
argument only needs the limit e on those histories. In particular
4 is admissible by the same rate construction as 5, evaluated with
limit 4. The last two blocks still use 29 in both evaluations.
Sum the differences, add the row spill once, multiply by the
nonnegative tick weight and take the ceiling.

## Schedule calculation

[ReaderSweep2752.py](scripts/ReaderSweep2752.py) uses exact rationals
and the original directed valued function. For each count and last
endpoint keep a minimum unweighted sum with its mask. Removing the
last bracket of any candidate leaves an admissible prefix. Replacing
that prefix by the minimum with the same count and predecessor
preserves the last difference and can only lower the sum. Conversely
every such extension is admissible. Induction from the empty prefix
proves the recurrence exact. Monotonicity of the final row operation
preserves minimality. A second induction splits off the last row,
now adding whole tick ceilings at fixed total count. Lexicographic
ties affect only the witness. In Lean it suffices to certify the
selected masks and their sums. No optimality proof is needed there.

## Results and trade direction

Run python3 -I -B docs/reduction/scripts/ReaderSweep2752.py.
The SHA256 of the 624 candidate lines (width, load, count, ticks,
decimal mask separated by single spaces and terminated by LF) is
`cdbb3a9041bb9fe12857651157424567b441a0dedd3cee39b01b634fae8bd4f0`.
Bit zero denotes endpoint 1. Order rows by width then load.
The 239-bracket raw 78-byte mask vector has SHA256
`496cdf346684e7f2b3d183e066eff332b9f4cda769873a4fa9f37a76492ca7cb`.
Replaying it with the original bound function on each selected
subsequence gives row ceilings summing to 1272475, 3949236 and
109088 at widths 16, 32 and 64 respectively.

|Count|Sweep ticks|Two-pass s|Direction vs old H287|Tick change|
|---:|---:|---:|---|---:|
|287|5067183|517|buy|−267943|
|265|5134135|472|buy|−200991|
|244|5276834|428|buy|−58292|
|239|5330799|417|buy|−4327|
|235|5382179|409|spend|51253|
|216|5781859|369|spend|446733|

Compare H287 at 5335126 ticks and 517 s. At fixed count 287
the grid substitution buys 267943 ticks. Shortening that new
schedule to 239 spends 263616 of them, saving 100 s with 4327
ticks left. These are successive steps. The 239 result supersedes
both steps. Do not also credit B4one or B4eight from HeavyBuy2752.
Against the old 624 schedule at 5284316 ticks and 1220 s, choose
244 to save 7482 ticks and 792 s at the cost of the common 4096 B
interpreter allowance. The predicted source difference between
masked schedules is zero under the same fixed-width decoder.
Seconds are ceilings of 2(2N−78)9900/19000, unmeasured.

With the tight split and special deletion of 20 from HeavyTrades,
the 239 option gives 109 × 4002 / 4379 plus
(5330799 + 388974389 + 9278170 + 236771465) / 1048576,
below 710.306 μG. This remains conditional on the row certificates,
other three estimates and physical coverage. The offline replay
checks arithmetic only.

## Independent enumeration for ImplicitSweep2752

Conditional pass at e4d24fb1c on bramcohen/astra-w23-census.
I checked the code and separately enumerated all 256 bytes on
each of the 78 rows using the same valued arithmetic. For each
byte append 29 to the increasing subsequence of 1,2,3,4,5,6,8,13.
The predecessor zero at the first endpoint denotes subtraction
of zero. Every directed difference was nonnegative. Keep the least
pair (unrounded weighted price, byte) in each population-count
class before taking its ceiling. This gives the same tie rule by
strict positivity of the weights and constancy of spill per row.
The 702-line digest agreed at
`f37c2588e50fe6a9e270f54345f7e1485471fe5b742b93322d6ed40c40e9bace`.
The decoded byte vectors independently sum by width to
1264341 + 3900227 + 108854 and 1276530 + 3912980 + 135221.

Convolving the rounded length costs by minimum over complementary
lengths through 287 gave 5338581 at 234, 5324731 at 235, 5285611
at 238, 5273422 at 239 and 4988286 at 287. Scanning all lengths,
235 and 239 are the first counts meeting 5335123 and 5284313
respectively. This tests all shorter counts without assuming
monotone improvement from every extra bracket. Thus from 5284316
the joint change to 239 with the three-tick separate endpoint
deletion recovers 10891 ticks. The two-pass arithmetic saves
1220 − 417 + 1170 = 1973 s conditional on the throughput and
deletion assumptions. The shared valued implementation, coverage,
source allowance and kernel timing still require their own checks.
