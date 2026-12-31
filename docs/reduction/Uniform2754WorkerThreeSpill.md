# Loads ten through twelve and the prefix carry

> **Walk update.** The separate carry and spill tests still apply. The
> corrected Walk ceilings for loads 10–12 sum to 0.962421678 µG.
> See [Refined Walk bills](Uniform2754WorkerThreeWalkBill2752.md).

**Paper result, unrefereed.** Under the same input identifications
as [Walk](Uniform2754WorkerThreeWalk.md) §1, the three upper bounds
for [joined](../../src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean) 76–78 are as follows. The arguments are
q−1 for each load q. Every price below is in billionths of a µG.
The three middle columns each sum eight separate upward roundings.

| q | Width 16 | Width 32 | Width 64 | Walk sum | fiveReference |
|---:|---:|---:|---:|---:|---:|
| 10 | 79,571,314 | 6,767,106 | 54,473 | 86,392,893 | 100,881,815 |
| 11 | 206,563,670 | 19,156,733 | 154,601 | 225,875,004 | 261,930,691 |
| 12 | 473,232,743 | 47,909,788 | 387,947 | 521,530,478 | 599,609,167 |

The three loads total **0.833798375 µG**, 0.128623298 µG below
their [reference sum](../../src/Uniform2754ChainRadiusProofJointShiftForecast.lean) 50–54. Adding the first nine
loads from Walk gives **0.870406946 µG**. For the natural deck of
[Warm](Uniform2754WorkerThreeWarm.md) this leaves the sufficient
condition

    ∑ joined t ≤ 116.708499054 µG                  for 12 ≤ t.val ≤ 27.

The remaining references sum to 112.459105313 µG. Equivalently
the allowed signed excess is 4.249393741 µG on that range.
These bounds do not certify the remaining loads or the warm
policy inputs.

## 1. The transfer at each update

Read [settings10, settings11 and settings12](../../src/Uniform2754ChainRadiusProofJointShiftReplayQ9To15.lean)
30–70. Keep the two incoming data structures of
[Six](Uniform2754WorkerThreeSix.md) §5 separate. W is the kept
mass on marked states. O(l) is the amount already carried at
follower count l. In particular **do not** broadcast O into W
before the next update. Broadcasting is used to evaluate a
prescription in the walk.

At start use [root and erased](../../src/Uniform2754ChainWarmProofTraceLight.lean) 66–67, 102–106 and 170–182.
Afterwards update the kept mass by the same fold and feed as
in Six, dropping destinations with more than nine followers
plus first-age entries **before** the threshold test. Call the
kept vector W′. Let R(j) sum the rounded rejected destinations
of follower count j within that cap. Equations [clip and reject](../../src/Uniform2754ChainWarmProofTraceLight.lean)
85–100 give exactly these rules, including a rejected first tag
on an empty age. The scatter loop uses the cap on the *new*
layer l=k+age+h+z. The amount folded into the current row uses
the old kept mass without any such new-layer restriction.

For a fixed step let V be the corresponding first or middle book.
For each l define G(l) as the sum of W over eligible states with
l followers. Eligibility requires the first tag to fit its age.
All stored states satisfy this by the start test and clipping.
Thus `gross (eligible W)` is an ordinary sum by follower count.
For n additional arrivals put

    H(l,n) = [X^n] (1+4X)^a (1+2X)^(q−l−a),     a=min(2,q−l),
    P(l,n,j) = max over 0≤t≤n of
               ( V(l+n,n,t)[2j] + [j<l+n] V(l+n,n,t)[2j+1] ).

Brackets on V read decoded amounts. Put P=0 when j>l+n. The
first formula is the binomial expansion of [share](../../src/Uniform2754ChainWarmProofTraceLight.lean)
120–121, and the second is [top](../../src/Uniform2754ChainWarmProofTraceLight.lean) 126–129. Use
0≤l≤q and 0≤n≤q−l with n<26. The two integers before rounding
are

    A(j) = Σ O(l) H(l,n) P(l,n,j),
    B(j) = Σ G(l) H(l,n) P(l,n,j) [l+n>9].

By [projection, spill and transfer](../../src/Uniform2754ChainWarmProofTraceLight.lean)
131–146 and [old](../../src/Uniform2754ChainWarmProofTraceLight.lean) 178–182 we must take

    O′(j) = R(j) + ⌈A(j)/2^500⌉ + ⌈B(j)/2^500⌉.

In particular the spill term reads the full previous eligible
mass at l, without subtracting the amount that survived the
thresholds. It pays every destination above nine even if no
kept entry reaches that destination. The book computations for
P therefore run through degree q. Projection and spill are
rounded **individually**, after both finite sums.

## 2. Other ranges in the walk

The tagged continuation, eligibility and degree arguments of
Walk continue to apply with the following explicit bounds.

* The absolute evaluation bound for a prefix book at R≤1445 is
  2·16R·(256R)^12 < 2⁵⁶⁰. The integer fold and feed tests of
  Six §5 still run before the corresponding reads. At every
  marked state used in a young row the prescription fits 192
  bits. At most 25 entries enter a young sum, below 2⁶.
  The largest field width is 198+14·12=366, below 590.
* For the tagged and final ranks the absolute sum bound
  16R·16·12!·(128R)^12·16·16 < 2²⁶⁶ suffices.
  Thus 320-bit fields suffice. For the last-book menu rank,
  2025·32400^12·4096^12 < 2³³⁵. Thus 352-bit fields suffice.
  Wider fields leave the lower-load coefficients unchanged.
* The isolated rear masks use the limit

      on             if on≤5,
      min(q,10)      if 6≤on≤10,
      11             if on>10,

  with on=s+p in Walk §3. These are precisely [compressed](../../src/Uniform2754ChainRadiusProofWide.lean)
  167–177, [blockLimit](../../src/Uniform2754OrderedRoster.lean)
  11 and [lateClass](../../src/Uniform2754ChainRimFeature.lean) 122–123. In the last case q≥on>10.
  The full rear range still applies to every other mask.
* For each of the three loads the script checks that every short
  first row has minimum degree at least one. The total degree of
  either row is at most q≤12 by [Menu](Uniform2754WorkerThreeMenu.md)
  §5. Thus only the short [region](../../src/Uniform2754ChainRimQuote.lean) 189–196 contributes.
  The higher reserve and the possible zero-degree case require
  separate treatment at larger loads.
* The menu lane sum uses at most twelve entrants. Its coefficient
  bound 17^12 < 2¹²⁸, the ordinary incoming bound of 16q bits and
  [Moments](Uniform2754WorkerThreeMoments.md) through degree q
  therefore cover the same reads as in Walk.

These checks justify the same four-position sum and final
width-by-stage ceilings. No extra rounding is made on the
continuation between stages.

## 3. Reproduction and a check of the rounding order

From the repository root run

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeSpill.py
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeWalk.py 10 11 12
```

[SixPrefix](scripts/Uniform2754WorkerThreeSixPrefix.py) forms H
by summing over the two types of arrivals. As a cross-check,
[Spill](scripts/Uniform2754WorkerThreeSpill.py) multiplies the
linear factors one at a time and enumerates marked states to
compute G. It compares grouped prices to the actual transfer
at every load, width, update and output count below. The check
uses the same decoded book coefficients. The last column counts
the indices where rounding (A+B)/2^500 just once would give
a smaller answer.

| q | Transfer checks | Positive spill | Changed by combining |
|---:|---:|---:|---:|
| 9 | 180 | 0 | 0 |
| 10 | 198 | 198 | 78 |
| 11 | 216 | 216 | 96 |
| 12 | 234 | 234 | 109 |

All 828 comparisons pass. All 648 entries above load nine have
positive spill and 283 would change with a single rounding.
The SHA-256 of the check's standard output is
`dce757af28db0d6313a12ce9902e17624e6276efde6dfd7b51bab4ec17a12e33`.

[Walk](scripts/Uniform2754WorkerThreeWalk.py) with the three
arguments above prints all 72 prices and their per-load digests.
Its last line is

```text
total in billionths of a micro-unit 833798375
```

The SHA-256 of this second standard output is
`1254cd4791271b3c5852a46b20756726653a9ffc554cac87681cd8b3d63513bc`.
The argument-free command still runs loads three through nine.
