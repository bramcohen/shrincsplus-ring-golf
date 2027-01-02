# Reuse the radius bank for scalar bills with 1 ≤ k ≤ 8

W21.68 follows W21.67 and RadiusRebuild2752 at ca401d022.
Keep the exact continuation and its seed, radii and root tests.
For 1 ≤ k ≤ min 8 q use the already verified bank as an upper
bound on F divided by Y. For k = 0 or k > 8 keep the exact
survivorTotals. Apply the descending scan to either list.

## Why the radius comparison suffices

Use ScalarV2 at 1430b5574. In Uniform2754.ChainDetailed.Product
the proposed interface is

~~~lean
theorem rad_survivor (L : Uniform2754.Small.Packed.Low)
    (u b q k m : ℕ) (T : ℕ → ℕ → ℕ) (R : ℕ → ℕ → ℕ → ℕ)
    (hb : b < 11) (hk : k ≤ min 8 q) (hm : m ≤ q-k)
    (hrad : checkCellRadii L q u T R = true) :
    (survivorTotals L u b q k (T (b+1))).getD m 0 ≤
      R b k m * yCommonDen u b q k

theorem bill_le_scaled (p d N w Y : ℕ) (F U : List ℕ)
    (hw : w ≤ N)
    (hle : ∀ m ≤ N, F.getD m 0 ≤ U.getD m 0 * Y) :
    selectorBill p d N w F ≤ selectorBill p d N w U * Y
~~~

Put n = k+m, r = alphabet (shape u b), D = fullDenom u b k m
and H = (32768*r)^(q−n) 10000^(q−n). The index m is in range.
After List.ofFn lookup and totalNeq, the summands for i > n
vanish by the yInt test. For i ≤ n, q−(n−i) = (q−n)+i.
Distribute powers and pull out H. The result is H times
dot (L (shape u b) k m) (T (b+1)) n. Also
Y = yCommonDen u b q k = H · (D · 10000^n) by adding exponents.
Apply ceil_bound with positive denominator (every alphabet is
positive), then the three List.all_eq_true eliminations of
hrad and natLeBool_iff. Multiplication by H preserves the
inequality. This proves rad_survivor.

For bill_le_scaled use totalNeq twice. Each i ≤ w and j ≤ N−w
gives i+j ≤ N. Multiply hle at that index by selPairInt,
sum and distribute Y out. All factors are natural numbers.

With N = q−k take U = List.ofFn (n := N+1) (fun m => R b k m.val).
It suffices to check selectorBill p d N w U ≤ T b k · (111*d)^N.
Multiply this test by Y and use both lemmas to recover the
original bound. The radius hypothesis is obtained independently
from the table proof before constructing the block checks.
Keep the bank between T and the scalar step modules. Never use
the final scalar certificate as the source of hrad. For shared
suffixes transport the original block conclusion as before.

## The converse fails

Even abstractly take N = 1, p = d = 1, F = [1,1], Y = 2,
T b k = 1, w = 0. The exact bill is 222, meeting the limit
222. Rounding each quotient up gives U = [1,1]. Its bill is
222 against a limit of 111. The implication needed above
goes in one direction only.

The actual bank also fails the proposed stronger test at
q = 9, u = 16, b = 2, k = 0, w = 9 despite passing the
exact test. Across the 33 cells the stronger check had 131
misses for k = 0, all at w = N. None occurred for 1 ≤ k ≤ 8.

## Replay and estimate

~~~sh
python3 -I -B docs/reduction/scripts/ReaderRadBill2752.py < docs/reduction/scripts/ReaderSelector2752.py > "$scratch/radbill.py"
python3 -I -B "$scratch/radbill.py"
~~~

Generated script digest
1a1ea4322ef30ad858ebb49ae9264f879bfbe1b59ec1a5f3284d404299e41941.
All tested radii including k = 0 equal the ceiling of the
independently computed F entry divided by Y. For the chosen
2232 rows all 32644 stronger comparisons passed. The original
57405 exact comparisons and W21.67 digest are unchanged.

This avoids 376716 live scalar dot summands beyond W21.67,
counting no tail padding and no positive m for shape zero.
Keep the entire cost of creating and checking the radius bank.
At 300 microseconds per eliminated summand across build and
replay this would save 113.01 CPU seconds. Reserve 38.01 seconds
for the 32644 bank lookups and transport, giving −75 CPU seconds
at 0 μG and +14000 B for the proof and adapters. At zero
displacement the overhead is 38.01 s. No credit for smaller
selector operands. Pilot the bank access path before using any
time estimate. In particular this assumes a materialized bank
and no regeneration of dot products during lookup.
