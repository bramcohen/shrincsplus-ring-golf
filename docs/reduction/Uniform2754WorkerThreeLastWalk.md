# Completing the terminal sum on the natural deck

> **Walk update.** The corrected Walk ceilings for loads 20–28 sum to
> 79.723114921 µG. With all earlier loads, using the three paid bounds at
> 3–5, the terminal total is 114.847216979 µG.
> See [Refined Walk bills](Uniform2754WorkerThreeWalkBill2752.md).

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

Put q = t.val+1. The conclusion needed in §3 is an upper
bound on `joined t`. The two load ranges have different inputs.

* **6–19.** [joinedBound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean#L67-L108) already gives the Lean reduction
  from `measured t` to the sum of eight subtotals at the
  published settings. For each q the source supplies
  [flight6](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftLightSmallUse6to7.lean#L41-L42) through [flight19](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftReplayQ19.lean#L93-L94) by
  [flightUpper](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftLightTop.lean#L97-L103) with [validated](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceReady.lean#L34-L38), the
  corresponding check and readiness proof. Applying
  [entire](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean#L146-L162) finishes the reduction.
  The numerical bound on **the sum of the eight subtotals**
  is the paper input here.
* **20–28.** [joined](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean#L86-L88) is `measured t` by definition.
  The [last nine branches](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean#L109-L117) use `le_rfl`.
  Here the paper input is a numerical bound on
  [measured t itself](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftJoined.lean#L32-L45). Equation (1) below is one way
  to obtain it. Any direct upper bound on this quantity
  also suffices.

For the last nine loads use the grid above and the
identifications of [Walk §1](Uniform2754WorkerThreeWalk.md).
For width u and weight w = `weight(u,q)` in
[SixInputs](scripts/Uniform2754WorkerThreeSixInputs.py), choose

    H i t = (⌈10000 u^q / w⌉, ⌈10000 · 2^192 / w⌉),     u = width i.

Each of the 27 weights is positive. These are rational ceiling
divisions. The thresholds at other indices are immaterial and
may be set to (0,0). By [Thresholds and Check](../../src/Uniform2754ChainRadiusProofJointShiftReplayTotal.lean)
41–45 we can choose H, provided we check the six tests at
each of these widths and loads.

The convention agrees with all three pairs in `settings19`.
In width order the exact ceilings are

```text
(1,    15069632479549591020380023)
(1,    17101809867907415414443072)
(1719, 519285224570545157224967746)
```

Here w includes the full scale and load weight in `SixInputs`.
[SixPrefix](scripts/Uniform2754WorkerThreeSixPrefix.py) reads
the published settings through load 19 and computes the two
ceilings above for loads 20–28. Section 5 checks the agreement
at 19. The high-load argument uses its own H throughout.

The Lean source already gives the conditional implication.
[LateFlight.flight](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754LightFlight.lean#L72-L85) takes checked streams to
`Check` at each of the nine loads. In
[Sources.joined_large_of_charges](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754LightLargeTickets.lean#L20-L50) supply that
check at the chosen thresholds, first and terminal sources,
menu steps and prices, prefix equalities, fits, ticket charges
and `checkedUnits`. The proof gets `ready` from the prefixes
and fits, applies `flightUpper` and `entire`, and concludes
`joined t ≤ ceiling / 10^9`. The load instances remain open.
This describes the source implication, without a build claim.

Writing every guard test as in [§5](#guard-rows) takes
9,487,009 to 14,225,868 bytes per load, or 106,334,342 bytes
in all. Even the nonzero rows alone take 79,247,535 bytes,
above 32 MiB. The smaller Stream input in §5 omits these
expanded rows. Neither size is a lower bound for a proof.

For the numerical proof here, the two steps are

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

## 5. How much data would the six tests need?

**Source estimate.** Extending the load-19 Stream layout to
loads 20–28 gives **1,677,542 bytes** for nine sets of 21 Lean
files. The largest set is about 211 kB. A separate serialization
of all the generated rank grids would take 883,105,217 bytes
in the text format below. [warmStage](../../src/Uniform2754ChainWarmProofTraceStreamFast.lean)
39–49 computes these grids during elaboration. The smaller
figure is the relevant one for source control. The calculation
gives no bound on elaboration time, peak memory or object size.

To reproduce both estimates from `docs/reduction`, run

```sh
python3 -IB scripts/Uniform2754WorkerThreeCheckSize.py 19 20 21 22 23 24 25 26 27 28
```

[CheckSize](scripts/Uniform2754WorkerThreeCheckSize.py) observes
the prefix before adding transfer to the rejected mass. All
counts include three widths and six updates. Load 19 serves
as a control. All 60 decimal lists agree entry for entry with
the 21 checked-in modules, including [this first stage](../../src/Uniform2754ChainWarmProofTraceStream16Q19S0.lean).
At loads 20–28 the script constructs the same 60 lists per load,
with 13,500 entries altogether. The peak column counts the bits
in the largest sum of eligible gross and old debt at the same
k before an update. This checks the stronger comparison in
[fromSaved](../../src/Uniform2754ChainRadiusProofJointShiftLightSaved.lean) 60–65, strictly below 2^192.

| q | List entries | List bytes | Peak bits | Stream source bytes |
|---:|---:|---:|---:|---:|
| 19 | 1,200 | 23,155 | 187 | 155,024 |
| 20 | 1,260 | 23,645 | 187 | 164,240 |
| 21 | 1,320 | 24,204 | 187 | 166,980 |
| 22 | 1,380 | 24,653 | 187 | 176,176 |
| 23 | 1,440 | 25,032 | 187 | 178,743 |
| 24 | 1,500 | 25,440 | 187 | 187,898 |
| 25 | 1,560 | 25,949 | 188 | 190,602 |
| 26 | 1,620 | 26,234 | 188 | 199,641 |
| 27 | 1,680 | 26,487 | 188 | 202,103 |
| 28 | 1,740 | 26,782 | 188 | 211,159 |

List bytes count the decimal brackets and commas with no spaces
and one LF per list. The lists are `wild0` through `wild6`,
`kept0` through `kept5`, `low0` through `low5` and `fine`.
For source bytes start with the actual UTF-8 size at load 19.
Replace the lists and the two thresholds, once in the setup
and once in each stage. The load and its successor stay two
digits. Extend the proof lines, append expressions and simp
lists in the same format as at load 19. Each of the 18 stages
has one check per l and three map proofs in blocks of two
indices, with a singleton last block when needed. This yields
18(q+1) individual checks and 54⌈(q+1)/2⌉ map blocks per load.
The estimate excludes imports by consumers, wrappers and any
further splitting needed to stay within resource limits.

### Guard rows

`Check` is a proposition. For a reproducible byte count use
one ASCII line `u r l i g F G x y`, single spaces and LF, decimal
integers with no padding. For stage r, x is the age polynomial
evaluated at one and y is the unrounded dot bound before adding
2^500. Use y=0 for l>9. A nonzero row has x or y nonzero.
Sparse bytes count just those lines. The dot column counts
the rows with l≤9, including zero rows.

| q | Rows | Dot rows | Nonzero | Bytes | Sparse bytes |
|---:|---:|---:|---:|---:|---:|
| 19 | 96,120 | 84,060 | 38,135 | 8,862,450 | 7,722,198 |
| 20 | 111,258 | 95,220 | 39,755 | 9,487,009 | 8,077,527 |
| 21 | 127,908 | 107,100 | 40,985 | 10,078,845 | 8,361,584 |
| 22 | 146,142 | 119,700 | 41,890 | 10,649,555 | 8,585,612 |
| 23 | 166,032 | 133,020 | 42,599 | 11,218,902 | 8,770,196 |
| 24 | 187,650 | 147,060 | 43,054 | 11,784,162 | 8,909,909 |
| 25 | 211,068 | 161,820 | 43,369 | 12,361,124 | 9,021,147 |
| 26 | 236,358 | 177,300 | 43,575 | 12,958,154 | 9,111,256 |
| 27 | 263,592 | 193,500 | 43,645 | 13,570,723 | 9,173,584 |
| 28 | 292,842 | 210,420 | 43,741 | 14,225,868 | 9,236,720 |

The [part](../../src/Uniform2754ChainWarmProofTraceStreamSupport.lean) 129–136
loops run over l+i+g≤q with 1+[i>0] and 1+[g>0] choices for
the flags. Per stage this gives the coefficient of z^q in
(1+z)²/(1−z)⁴, or (q+1)(2q²+4q+3)/3. The 1,742,850 rows
at loads 20–28 include 382,613 nonzero rows. They are the
full mathematical domain, even where `gone` avoids a test.

### Rank proposals

For each l≤9 form the bank before clipping. Place each rounded
quotient for k and arm h in field k+(l+1)h of width 1024 bits
as in [Intake.read](../../src/Uniform2754ChainWarmProofTraceAgeIntake.lean) 11–12.
Each quotient fits 524 bits. Count one proposal per nonzero
bank entry. Payload counts minimal whole bytes per such natural,
without keys or lengths. Grid bytes instead use the nested lists
and trailing-zero removal in [Proposal.display](../../src/Uniform2754ChainWarmProofTraceStreamProposal.lean)
57–65, lowercase minimal `0x` literals, brackets, commas, no
spaces and one LF per grid.

| q | Proposals | Payload bytes | Grid bytes |
|---:|---:|---:|---:|
| 19 | 34,290 | 41,883,275 | 83,895,767 |
| 20 | 35,849 | 44,557,592 | 89,250,952 |
| 21 | 37,029 | 46,553,437 | 93,247,906 |
| 22 | 37,895 | 47,993,098 | 96,131,180 |
| 23 | 38,565 | 49,082,767 | 98,314,138 |
| 24 | 39,007 | 49,799,557 | 99,750,777 |
| 25 | 39,311 | 50,302,207 | 100,757,958 |
| 26 | 39,517 | 50,658,358 | 101,471,858 |
| 27 | 39,596 | 50,862,497 | 101,880,781 |
| 28 | 39,695 | 51,071,391 | 102,299,667 |

The size estimate supports using the same Stream file layout.
Certifying the high loads still requires the row proofs, the
six-stage identifications and the terminal inputs to (1).
