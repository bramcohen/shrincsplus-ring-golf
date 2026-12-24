# Completing the terminal sum on the natural deck

**Paper result, unrefereed.** On the [midpoint definitions](https://github.com/bramcohen/shrincsplus-ring-golf/tree/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src)
and the input identifications in [Walk §1](Uniform2754WorkerThreeWalk.md),
the terminal charge `dutyPrice (naturalDeck gridUnit)` is at most
**103.713903664 µG**. The allowance is 117.578906 µG. This is a
bound for the terminal component. The warm witnesses and the
conditions for using them are separate.

These are the last nine upper bounds, in billionths of a µG.
Each width column sums eight separate upward roundings.

| q | Width 16 | Width 32 | Width 64 | Upper sum | fiveReference |
|---:|---:|---:|---:|---:|---:|
| 20 | 7,119,060,499 | 1,498,020,943 | 12,774,230 | 8,629,855,672 | 9,528,364,544 |
| 21 | 7,729,877,876 | 1,785,138,686 | 15,339,709 | 9,530,356,271 | 10,463,003,386 |
| 22 | 7,754,365,506 | 1,967,542,553 | 17,060,014 | 9,738,968,073 | 10,651,947,646 |
| 23 | 7,001,044,083 | 1,951,030,856 | 17,063,931 | 8,969,138,870 | 9,743,583,707 |
| 24 | 6,690,863,244 | 2,048,220,193 | 18,073,531 | 8,757,156,968 | 9,469,674,618 |
| 25 | 6,252,488,819 | 2,103,534,545 | 18,757,496 | 8,374,780,860 | 9,009,923,581 |
| 26 | 4,736,637,953 | 1,751,708,741 | 15,837,145 | 6,504,183,839 | 6,951,792,537 |
| 27 | 5,301,155,989 | 2,154,702,993 | 19,762,374 | 7,475,621,356 | 7,952,517,236 |
| 28 | 3,881,749,899 | 1,734,784,317 | 16,222,831 | 5,632,757,047 | 5,952,297,343 |

The upper bounds sum to **73.612818956 µG**. The
[reference](../../src/Uniform2754ChainRadiusProofJointShiftForecast.lean) for the same nine loads sums to
79.723104598 µG. The comparison uses the reference only
after calculating each price.

## 1. From measured to eight subtotals

For q from 20 to 28 take t.val = q−1. By
[joined](../../src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean) 67–86 the quantity to bound here is
`measured t` itself. Use [grid and validated](../../src/Uniform2754ChainWarmProofTraceReady.lean)
34–38 and the identifications of [Walk §1](Uniform2754WorkerThreeWalk.md).
For width u and weight w = `weight(u,q)` in
[SixInputs](scripts/Uniform2754WorkerThreeSixInputs.py), choose

    H i t = (⌈10000 u^q / w⌉, ⌈10000 · 2^192 / w⌉),     u = width i.

Each of the 27 weights is positive. These are rational ceiling
divisions. The thresholds at other indices are immaterial and
may be set to (0,0). By [Thresholds and Check](../../src/Uniform2754ChainRadiusProofJointShiftReplayTotal.lean)
41–45 we can choose H, provided we check the six tests at
each of these widths and loads.

The source implication we use is

    measured t  ≤  Σ_{p=0}^7 flightStage grid H t p
                ≤  Σ_{p=0}^7 subtotal grid H t p.                  (1)

Here the first bound is [flightUpper](../../src/Uniform2754ChainRadiusProofJointShiftLightTop.lean) 97–103. Use [stageEq](../../src/Uniform2754ChainRadiusProofJointShiftLightLoad.lean) 99–107
to replace each flight stage by the corresponding stage.
For the second bound apply [finalTicketBound](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean) 131–144
under the nonnegative weights in the subtotal, exactly as in
[entire](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean) 146–162. There are two premises for `flightUpper` besides correctness of
the grid. The following verifies them on paper with the integer
checks in [SixPrefix](scripts/Uniform2754WorkerThreeSixPrefix.py).

### Check

For each of the 27 pairs use [binding](../../src/Uniform2754ChainWarmProofTraceLightBridge.lean)
37–42. Start at `root` with the two thresholds, carry rejected
mass by follower count, and use [state and test](../../src/Uniform2754ChainWarmProofTraceLight.lean)
166–181 at updates 0 through 5. Keep the two separate carry
ceilings of [Spill §1](Uniform2754WorkerThreeSpill.md).
For every (l,i,g,F,G) in [guards](../../src/Uniform2754ChainWarmProofTraceLight.lean) 69–80
check the following.

1. For state entries z at fixed l,i,g,F,G with third age c
   and flag h, let p=q−l−i−g and (a,b) be the age parameters.
   Sum

       z a^c 5^h 3^(c−h) (a+b)^(p−c).

   This is [foldAge](../../src/Uniform2754ChainWarmProofTraceAgeIntake.lean) 14–18 evaluated at one.
   It is strictly less than 2^1024. With the variable replaced
   by 2^1024 the nonnegative coefficients therefore occupy
   separate fields. Check that the decoded sum equals the
   first sum and no high bits remain. Divide each field by
   a^p with upward rounding, as in [sample](../../src/Uniform2754ChainWarmProofTraceFlow.lean) 22–30.
2. Feed the resulting entries through the two groups of the
   second age as in [Six §5](Uniform2754WorkerThreeSix.md).
   For the resulting l≤9 accumulate each input times the sum
   of both decoded coefficient lists, dropping the forbidden
   second entry at j=l. This is the dot product against
   [Packet.bound](../../src/Uniform2754ChainWarmProofTracePacketCore.lean) 11–16. Verify that it
   plus 2^500 is at most 2^1024, exactly [enough](../../src/Uniform2754ChainWarmProofTraceFlow.lean)
   36–37. For l>9 the second guard is already true.

The code uses sparse counters. An absent age row has zero
polynomial. An absent dot product has zero sum and 2^500≤2^1024.
Consequently the comparisons include the zero rows as well.
After the comparisons apply the ceilings, clip at the late
threshold and update the carry. The next check is on that new
state. This proves `Check grid H t` by the six successive tests.

### Ready

For j=0,…,5 form [warmSource](../../src/Uniform2754ChainRadiusProofJointShiftLightSaved.lean) 55–58 from the state
and carry at j. In [jointSource](../../src/Uniform2754ChainRadiusProofJointShiftLightGross.lean) 66–67 the carry for k
is added once **at every marked state** with that follower
count. The script enumerates [allMarked](../../src/Uniform2754ChainWarmProofTraceFrame.lean) 75–82
and checks that the current state has no other support. Every
resulting value is less than 2^192, including entries where
only the carry is present. For each young y in the image this
covers [withOld](../../src/Uniform2754ChainRadiusProofJointShiftAgeFiber.lean) 48–55 with 0≤z≤ageLimit and
0≤t′≤min(z,1). Thus [encodeStored](../../src/Uniform2754ChainRadiusProofJointShiftLightStore.lean) 82–91 supplies the
required `Stored` statement and hence [ready](../../src/Uniform2754ChainRadiusProofJointShiftLightTop.lean) 55–57.

This verifies (1) with 162 prefix updates and 162 checked
prescriptions. The seventh prescription at j=6 enters the end
directly. It needs no packing into 192-bit fields.

## 2. Changes to the terminal calculation

Apply [High regions](Uniform2754WorkerThreeHighWalk.md) §§1–4
to the right of (1), with the following limits.

* Allow front degree n=0. Use the same two choices of reserve
  and check across the same range of μ that every first row
  has zero fresh count. Products with the early rows still
  have zero fresh count. In the notation there the overlap
  satisfies i≤min(h,e−a), so D=n+e−a−i≥n and D≥e−a.
  Use 0≤D≤q−c and 0≤c≤q, including c=q. In particular
  the D=0 fee uses 0! = 1. The proof of the terminal recurrence
  requires j+D+a≤q and y≤D+a, both unchanged.
* In [splitLanes](../../src/Uniform2754ChainRadiusProofJointShiftLightSplitMenu.lean) 91–102, where b=q−c, impose
  p≤min(25,b) on the **combined** hot and cold exponent p.
  The factor support already implies p+D≤b. In the code the
  hot exponents are t,h and the cold ones u,l, so the extra
  test is u+t≤25. The restriction on fresh entrants in
  [Walk §2](Uniform2754WorkerThreeWalk.md) is separate. At
  r due positions the test there is 2r≤e+l<26+2r.
* The prefix [transfer](../../src/Uniform2754ChainWarmProofTraceLight.lean) 131–146 has yet another
  restriction. In both projection and spill require the
  **new** count h+y<26. The old count l enters the spill
  test l+h+y>9. In particular an old count of 26 by itself
  does not prevent a projection.

There is no positive lower cutoff on D in the final nine loads. A bound
using only positive D at those loads would have to account
separately for the zero-degree contribution.

### Exact signed work

In [SixRank](scripts/Uniform2754WorkerThreeSixRank.py) and
[SixEntry](scripts/Uniform2754WorkerThreeSixEntry.py) use
576-bit fields. The argument of High regions §2 with R≤1445
gives

    16R · 16 · 2 · 128 · 28^8 · (128R)^28 < 2^555.

This counts absolute values before cancellation. It is valid
also for lower degrees. In the prefix, the two phase sums
together have absolute bound 32R (256R)^q < 2^(19q+18).
At q=28 that exponent is 550. Thus the original 560-bit
fields suffice, as do the centered residues of High regions
§2 for individual phases.

For the last book put R=2025. In
[MenuRank](scripts/Uniform2754WorkerThreeMenuRank.py) the
three nonnegative linear forms C,A,B have values at one
bounded by 16R,256R,256R respectively. This is checked on
every projected word. At fixed projection mask the total
frequency is R. Consequently a coefficient in

    Σ frequency · C^s A^(p−t) B^t

is at most R (256R)^q < 2^(19q+16) for s+p≤q. In particular
R (256R)^28 < 2^543. The same 560-bit base as before also
works for evaluation by direct powers. The denominator
R (16R)^(s+p) 4096^p may be larger. It is used in an ordinary
integer division **after** extraction and does not occupy
a coefficient field.

To generate all rows with one pass per projected word use
Z=2^(19q+16). Multiplying by the form with coefficients a,b
is the update x ↦ ax+Zbx. Start at the frequency and run the
outer loop on the power of B, the next on A, the inner on C.
At indices t,i,s the summand therefore contributes to the row
(s,t+i,t). Sum the words at fixed mask. The bound just proved
allows extraction by successive remainders modulo Z.
Invert over supersets of the mask **after** extracting the
sixteen integers for each survivor count. Then take the
positive part and the upward division of [Menu §4](Uniform2754WorkerThreeMenu.md).
Combine survivor counts of at least six only after those
divisions. This gives the same rank inputs as direct powers.

### Unsigned work

For the young polynomial at most 2q+1≤57 masses below 2^192
enter the initial sum. Its value is strictly below 2^198.
By [Six §6](Uniform2754WorkerThreeSix.md) the bit count is at
most 198+14q≤590. The ordinary count is at most 16q≤448.
At the endpoint the strict inequality in the initial sum
still gives a value strictly less than 2^590.

In the [native helper](scripts/Uniform2754WorkerThreeHighWalk.cpp)
the exact hot and cold coefficients fit since 17^28<2^115.
The signed hot difference is formed exactly before taking
the maximum. Falling factorials now use 128-bit integers,
since 28!<2^98. In the binomial update before division the
product is at most 28 · 2^28. On conversion of any positive
integer with more than 64 bits, shift out the excess bits
and add one if any were nonzero. Normalize a carry of 2^64
as in High regions §4. Thus all three kinds of integer
inputs are rounded upward or represented exactly. Each key
in a given cache has a fixed number of five-bit fields,
at most twelve, with each field checked below 32.

Use the same monotone propagation and final rational ceiling
as in High regions §§3–4. This includes each fee ceiling,
the root of value zero, and separate rounding at each width
and stage. The calculation changes neither the position
weights nor the natural deck.

## 3. Adding the prices

For t in Fin 28 write q=t.val+1. Define U(q) as follows.
Take zero for q=1,2, where `joined` is zero by
[Warm](Uniform2754WorkerThreeWarm.md). For other q take the
width sum in the indicated table divided by 10⁹. Here are the
subtotals in billionths of a µG.

| Loads | Number of roundings | Sum | Source |
|---|---:|---:|---|
| 3–9 | 168 | 36,608,571 | [Walk](Uniform2754WorkerThreeWalk.md) |
| 10–12 | 72 | 833,798,375 | [Spill](Uniform2754WorkerThreeSpill.md) |
| 13–19 | 168 | 29,230,677,762 | [High regions](Uniform2754WorkerThreeHighWalk.md) |
| 20–28 | 216 | 73,612,818,956 | §§1–2 above |
| Total | 624 | 103,713,903,664 | |

By (1) and the earlier tables, `joined t ≤ U(q)` in each
case. Thus [measuredBound](../../src/Uniform2754ChainRadiusProofJointShiftJoined.lean) 32–51 and
[joinedBound](../../src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean) 88–117 give

    dutyPrice (naturalDeck gridUnit)
      ≤ Σ measured t ≤ Σ joined t ≤ Σ U(q) = 103.713903664 µG.           (2)

The balance under the terminal allowance is **13.865002336 µG**.
In particular, take δ(t) = U(q) − fiveReference t. Keep its sign.
By [fiveSum](../../src/Uniform2754ChainRadiusProofJointShiftForecast.lean) 50–54,

    Σ δ(t) = 103.713903664 − 113.464707401 = −9.750803737 µG
           ≤ 4.114198599 µG.

These are the pointwise and net inequalities of
[joinedPaid](../../src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean) 125–132. To use its conclusion about
`retainedAt` one must also supply `Current` and
`GridInvoice.Accepted grid K Y`.

**Alternative for loads 3 to 5.** Their contribution here is
20 + 630 + 16,156 = 16,806. This leaves 103,713,886,858 for loads
6 to 28 against the sufficient ceiling of 116,196,386,432 in
Warm. Even replacing 16,806 by the three coarser source bounds
totalling 1,382,519,568 gives **105.096406426 µG** overall.
The calculation in (2) uses the Walk values throughout.

**Conditional posted price.** On the direct offset route of
[Warm](Uniform2754WorkerThreeWarm.md), with the repaired
`Current`, compatible load witnesses and `afterNine`, (2)
gives

    posted four ≤ 958.914184783 + 103.713903664 = 1062.628088447 µG.

The offset price 958.914184783 excludes the truncation fee.
In [retainedPrice](../../src/Uniform2754ChainRimWarmSweep.lean)
114–115 that fee is added to the sum of amounts. It cancels
from both sides of `combinedPrice` when bounding the posted
table. To bound retained charges add 0.123 µG once to
1062.628088447, giving **1062.751088447 µG**. The direct route
requires no identification of the offset charge with the grid
invoice. No warm witness, repair, implementation or integration
claim follows from the terminal arithmetic.

## 4. Reproduction

From the repository root, use Python 3.11 or later with
assertions enabled. [HighWalk](scripts/Uniform2754WorkerThreeHighWalk.py)
builds the [kernel](scripts/Uniform2754WorkerThreeHighWalk.cpp)
using `CXX` or `c++` with C++20 and unsigned 128-bit integers.
The loads run in sequence. Individual invocations on smaller
groups of distinct loads give the same per-load comparison.

```sh
cd docs/reduction
python3 -IB scripts/Uniform2754WorkerThreeHighWalk.py 20 21 22 23 24 25 26 27 28
```

The final line should read

```text
total in billionths of a micro-unit 73612818956
```

These are SHA-256 digests of the 21 unrounded upper bounds per
load in the format of [High regions §5](Uniform2754WorkerThreeHighWalk.md).
They cover the integer mantissas and exponents before conversion
to billionths, including any upward rounding within the kernel.

| q | SHA-256 |
|---:|---|
| 20 | `278d48fcfcd01a70827b31de5b806277f78af6c01141acca4be0a44df7737ffe` |
| 21 | `5d4a0b85ebfefc46fa47ebd1fd0af622e4b402d45e47d38a882318923b1fe00a` |
| 22 | `01b96d0ab5cff7cc40bdcda0e996e7dc4039be3d19b09a29f4e4413e209dfa89` |
| 23 | `670a29f2f7020bb7c6f6149cf372de43c6d634d7b51d1b0fef7da5c96fb2be30` |
| 24 | `fc28d06bb4133d2625d61f807accabf4aaf80cdb5f825101aaf50f04d7607600` |
| 25 | `b7b1d1797e318521ecb83e948b0170ef2da8b194d60d01ecc876fd814b4e8258` |
| 26 | `ccbe64136e0638a8907a7c961f70361115697402db9981b49edcd7dec128eb71` |
| 27 | `8cd47b4610b8832d47dc04f69f1ae7fe39a2ee29ae2ff2871d893f66ee04ef43` |
| 28 | `7d6f1e8609406c385219f078195d5eba57d601157dd9f0e46833d2ce5ea720e7` |

To check the prefix separately, still in `docs/reduction`, run

```sh
python3 -IB scripts/Uniform2754WorkerThreeSpill.py 20 21 22 23 24 25 26 27 28
```

[Spill](scripts/Uniform2754WorkerThreeSpill.py) computes the
projection and spill by grouping source masses before applying
the row maxima. It checks both against the propagated carry
with separate ceilings. There are 18(q+1) comparisons per load.
Across all nine loads there are 4,050 comparisons, all with
positive spill. Replacing the sum of ceilings by a single
ceiling changes 2,640 of them. The largest saved bit counts
in width order are (186,185,183) through load 24 and
(186,185,184) thereafter. At total degree 28 the script
also compares 60 dense rows with direct powers.

To check the addition without running the long calculation use

```sh
python3 -IB scripts/Uniform2754WorkerThreeWalkSum.py
```

[WalkSum](scripts/Uniform2754WorkerThreeWalkSum.py) reads the
four published tables, the reference in the source and the
constants of [Warm](scripts/Uniform2754WorkerThreeWarm.py).
Optionally pass files of standard output as positional arguments,
one per run of `Walk.py` for 3–12 and `HighWalk.py` for 13–28,
with each load covered once. This also checks the 624 stage
entries against the width totals, and the load and run totals.
It checks addition only. To establish the individual prices
one must run the indicated calculations and check their
identification with the source as above.
