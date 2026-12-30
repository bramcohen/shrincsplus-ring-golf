# Walking the terminal sum through load nine

> **Walk update.** The original stage prices below use the earlier
> admission rule. The refined calculation gives 0.043159808 µG for loads
> 6–9, with loads 3–5 paid separately.
> See [Refined Walk bills](Uniform2754WorkerThreeWalkBill2752.md).

**Paper result, unrefereed.** Work at the [midpoint source](https://github.com/bramcohen/shrincsplus-ring-golf/tree/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src)
with the rank, menu, prefix and terminal inputs specified below.
For each load q in the table, [joined](../../src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean) 67–75 at index
q−1 is at most the last column divided by 10⁹, in µG. Each width
column sums eight separate upward roundings in billionths of a µG.

| q | Width 16 | Width 32 | Width 64 | Sum |
|---:|---:|---:|---:|---:|
| 3 | 8 | 6 | 6 | 20 |
| 4 | 587 | 36 | 7 | 630 |
| 5 | 15,269 | 877 | 10 | 16,156 |
| 6 | 180,423 | 11,096 | 93 | 191,612 |
| 7 | 1,305,873 | 86,662 | 702 | 1,393,237 |
| 8 | 6,647,628 | 477,945 | 3,847 | 7,129,420 |
| 9 | 25,842,667 | 2,018,600 | 16,229 | 27,877,496 |

The next table compares the same quantity in billionths of a
µG. The three closed theorems each add an **excess** to the
reference. The fourth column includes that reference. A dash
means the comparison uses no such theorem at that load.

| q | fiveReference | Closed excess | Closed upper bound | Walk upper bound |
|---:|---:|---:|---:|---:|
| 3 | 5 | [350,957,695](../../src/Uniform2754ChainRadiusProofJointShiftLightPriceThree.lean) | 350,957,700 | 20 |
| 4 | 763 | [54,625,308](../../src/Uniform2754ChainRadiusProofJointShiftLightFourOnce.lean) | 54,626,071 | 630 |
| 5 | 19,844 | [976,915,953](../../src/Uniform2754ChainRadiusProofJointShiftLightFiveTotal.lean) | 976,935,797 | 16,156 |
| 6 | 232,208 | — | — | 191,612 |
| 7 | 1,668,992 | — | — | 1,393,237 |
| 8 | 8,457,553 | — | — | 7,129,420 |
| 9 | 32,801,050 | — | — | 27,877,496 |

For loads 3–5 the paper calculation replaces 1.382519568 µG
by 0.000016806 µG. The existing theorems remain available as
a separate bound. Load 3 exceeds its reference by 15 billionths
of a µG after rounding. The aggregate for 3–9 is below the
reference sum by 0.006571844 µG.

This gives **0.036608571 µG** through load nine, including the
two zero loads of [Warm](Uniform2754WorkerThreeWarm.md). Thus a
sufficient check for the same natural deck is now

    ∑ joined t ≤ 117.542297429 µG                  for 9 ≤ t.val ≤ 27.

The [reference entries](../../src/Uniform2754ChainRadiusProofJointShiftForecast.lean) 50–54 for the seven loads
above add to 0.043180415 µG. The remaining reference sum is
113.421526986 µG, leaving 4.120770443 µG of signed excess.
These figures use the **same** 117.578906 µG terminal target
as Warm. Use the displayed bounds once in place of the earlier
small load bounds. The prices of the remaining loads and the
separate warm witness requirements are open.

## 1. What the calculation evaluates

Expand [subtotal](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean) 146–149, with the three widths,
four positions d and eight stages p in [finalTicket](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean)
118–130. Use the following inputs.

* The thresholds are [settings3 to settings5](../../src/Uniform2754ChainRadiusProofJointShiftLightSmallUse3to5.lean),
  [settings6 and settings7](../../src/Uniform2754ChainRadiusProofJointShiftLightSmallUse6to7.lean), [settings8](../../src/Uniform2754ChainRadiusProofJointShiftReplayQ8.lean)
  and [settings9](../../src/Uniform2754ChainRadiusProofJointShiftReplayQ9To15.lean). Each load uses its own triples
  of pairs, read from the source with a digest check.
* Use the grid books expanded by [Six](Uniform2754WorkerThreeSix.md)
  §§2 and 5, the menu policy and final book of
  [Menu](Uniform2754WorkerThreeMenu.md) §§1–4, and the terminal
  function of [Moments](Uniform2754WorkerThreeMoments.md) through
  degree max(4,q). The argument uses these defining expressions.
  Matching any replacement books, policies or generated inputs
  to them remains a condition on applying the result to that build.
* Use the weight of Six §6 at index q of the pooled list,
  including the factor 10⁶ and one unit cap. All four positions
  have the same weight. Every operation before the end of the
  walk is linear in its continuation. We can therefore sum the
  **four final integers** first and run the walk once. Upward
  division inside an individual fee stays inside that fee.

[Walk](scripts/Uniform2754WorkerThreeWalk.py) retains the
continuation as a function of the full tagged window. This avoids
the maximization over all windows with a common follower count
in the counter estimate of Six. It also avoids any assumption
about a stored counter, seed or table of 54 ceilings.

## 2. Selecting the final masks

Write a window as (k,x,y,z,tx,ty,tz), with k followers and x,y,z
the three ages. At block 7 take early and late entrants e,l with
k+x+e+l≤q and set c=k+e+l. The window in the fee calculation
changes **only k** to c by [advance](../../src/Uniform2754ChainRadiusProofJointShiftLightContract.lean) 30. In particular
the other counts can exceed the remaining capacity in total.

For each four-bit word m and position d in m form

    a = m mod 2^d,    t = 2a + incoming,    r = popcount(t).

This enumerates [missing](../../src/Alias29PartialRank.lean) 10, [due](../../src/Alias29PartialWord.lean)
14–15 and [needMask](../../src/Alias29ContactsPairStep.lean) 16–18. At stage zero
incoming is false and [selected](../../src/Uniform2754SmallDueTerminal.lean)
12–13 requires t≠0. At the end of a walk incoming is its last
output flag and either kind of t is allowed. In both cases keep
only

    0 ≤ s ≤ c−r,    2r ≤ e+l < 26+2r.

Indeed [eligibleWeight](../../src/Uniform2754ChainRadiusProofJointShiftPool.lean) 46–48 and [weight](../../src/Uniform2754ChainRadiusProofJointShiftWideFinal.lean)
25–30 have b=q−c. For a fixed s multiply the sum of the two rank
coefficients of Six §2 for demand t and output m by four if t=0,
and by one otherwise. For e+l≤5 take the signed sum over all
projections containing m, as in [basisWeight](../../src/Uniform2754ChainRadiusProofJointShiftPool.lean) 29–30.
For e+l>5 use the empty projection alone for every m. To see the
latter identity, sum the signed expression over all output words.
The inner sum for projection I is (1−1)^|I|, so only I=∅ remains.
This is [coveredFull](../../src/Alias29ContactsPairWidth.lean) 10–15. The wide case
still pays each selected m separately.

In [contracted](../../src/Uniform2754ChainRadiusProofJointShiftLightContract.lean) 62–73 multiply that weight by
`cached` at s,m,r. The front reads m only at positions above d
by [stackFees4](../../src/Uniform2754ChainRadiusProofJointShiftFront.lean) 54–58 and its zero-demand counterpart.
Consequently after the rank differences, weights with equal
(r,d,m−a,s) can be added. In particular each d retains its own
charge. This is the `selected` calculation in
[WalkFees](scripts/Uniform2754WorkerThreeWalkFees.py).

## 3. Evaluating a window fee

Use the four-position polynomial and integer tariff of Menu
§§2–5 with these changes to its bounds.

1. For the front use the specified position and suffix. Use
   μ=0 at r=0 and the coefficientwise maximum for
   r≤μ≤min(2r,c) at positive r by [groupInitial](../../src/Uniform2754ChainRadiusProofJointShiftGroup.lean) 37–39.
   The eligibility test implies r≤c. The rear uses the actual
   mask v in each rank term, with the two versions selected by
   [chosenFees](../../src/Uniform2754ChainRadiusProofJointShiftLite.lean) 38–39. In particular use the rear of
   [integerGroup](../../src/Uniform2754ChainRadiusProofJointSparse.lean) 29–33 or [integerGroupG](../../src/Uniform2754ChainRadiusProofJointShiftGroupDigits.lean)
   37–41 before summing over v. The cardinality maxima of Menu
   §5 are unnecessary.
2. With p entrants in the final menu let on=s+p. When v is {2}
   or {3} the upper index for the minimum of invoices is on
   for on≤5 and q otherwise. Indeed [compressed](../../src/Uniform2754ChainRadiusProofWide.lean)
   167–177 has z=q−s−p, and [blockLimit](../../src/Uniform2754OrderedRoster.lean)
   11 rounds 6…9 to 10 before clipping to q. The truncation
   at 11 in [lateClass](../../src/Uniform2754ChainRimFeature.lean) 122–123 has no effect here.
   Every other mask uses the ordinary full range.
3. Put B=q−c. We explicitly check all first rows with four
   positions, 0≤μ≤c≤q and the short reserve. Every term has zero
   fresh count and degree at least m₀=2 for q≤7, m₀=1 for q=8,9.
   All front products preserve this lower bound, and the degree
   D after pairing is at least the front degree by Menu §5.
   Thus c>q−m₀ contributes nothing. Only the short region can
   contribute since both row degrees are at most q≤9. Evaluate
   every fee at D≥m₀, including D=1 where necessary.

Here is the remaining calculation of [splitLanes](../../src/Uniform2754ChainRadiusProofJointShiftLightSplitMenu.lean)
78–99. Write n=B−x and Z=z for d≤1, Z=0 otherwise. A tag T
allows two bits (a,b) indicating a marked factor of weight four
and eight respectively. A set first bit requires T∈{1,2}. A set
second bit requires T∈{2,3}. The number of set bits must fit the
age count. These tests are [permitted](../../src/Uniform2754ChainRadiusProofTenCaps.lean) 133–137,
[eraseThree](../../src/Uniform2754ChainRadiusProofTag.lean) 13 and [budget](../../src/Alias29ContactsPairWindow.lean) 23.

* At age one apply the test to (tx,x). Form the hot and quiet
  coefficients of Menu §6, with a factors of weight four, b of
  weight eight and x−a−b of weight two. For each bit choice
  subtract the quiet polynomial from the full polynomial for
  the hot contribution. Maximize the two coefficients separately.
* Take allowed bits (a,b) at (ty,y) and (f,g) at (tz,Z) with
  a+b+f+g≤n. Put Y′=min(y,n−f−g), Z′=min(Z,n−Y′).
  Each pair (u,v) below denotes the factor 1+uX+vY.

| Pair | (1,1) | (1,2) | (1,4) | (1,8) | (2,2) | (4,4) | (8,8) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Count | n−Y′−Z′ | Z′−f−g | f | g | Y′−a−b | a | b |

Maximize the cold product coefficient by coefficient over these
choices. Indeed [legalFlag](../../src/Uniform2754ChainRadiusProofJointOwnerFlag22.lean) 27–34 and
[billFlag](../../src/Uniform2754ChainRadiusProofJointOwnerBookMenu.lean) 51–52 give exactly the two independent
tests for the near and away projections. [upperCold](../../src/Uniform2754ChainRadiusProofJointUpper.lean)
26–29, 39–40 and [decode](../../src/Uniform2754ChainRadiusProofTenCaps.lean) 192–203 give the displayed
multiplicities. [coldGroups](../../src/Uniform2754ChainRadiusProofJointPair.lean) 61–65 and [groupOf](../../src/Uniform2754ChainRadiusProofJointMap.lean)
33–34 give the two coefficients of each factor. The coefficient
sum is at most 17^q, below 2¹²⁸, so the packed lane reads agree
with ordinary coefficients as in Menu §6.

For a cold monomial X^u Y^l and hot or quiet monomial X^t Y^h,
take p=u+t and D=l+h. Automatically p≤B, t≤x, p−t≤n, D≤B−p
and h≤D. Every other index of the split sum has a zero factor
or fails its range. In the tariff use t on the quiet branch,
max(0,t−1) on the hot branch and

    recent before subtracting j and h = c + x + u.

This gives the `priced` and `dot_product` arguments, with the
subtraction of h done first. In particular the total length N
in Menu §5 still satisfies j+flags+N≤q. To check the second
branch of that maximum use j≤s+p, flags≤D+a′ for the shared
count a′, and c+x+u+l≤q. Each nonzero fee thus reads within
the Moments triangle. The last-book packed rank uses
2025·32400^(s+p)·4096^p < 2²⁵⁶ since s+p≤9.

After the fee is rounded, multiply by the hot or quiet
coefficient and the mask weight of §2. Sum at fixed (u,l)
separately for d≤1 and d>1. Each of these two groups uses one
common cold polynomial, so its dot product completes the sum
of all four positions.

## 4. Propagation and the prefix

At block 7 multiply the result of §§2–3 by

    M[e,l] · 4096^(q−e−l) · 23120^(q−k−e−l)

and sum over e,l. This is [rowWeight](../../src/Uniform2754ChainRadiusProofJointShiftRow.lean) 24–29 in
[fast](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean) 63–71. M is the incoming polynomial of Six §3
at load q. At this block its coefficients and all the rank
data are independent of width. For the ordinary incoming
polynomials at blocks 0…7, the base 2^(16q) suffices since
(1+8·den/2048)^q < 2^(16q) in every case. The late variable uses
the (q+1)st power of the base.

For each preceding block b expand [walk](../../src/Uniform2754ChainRadiusProofJointShiftLightWalk.lean) 73–81 with
cut 5. At fixed e,l let a=k+e+l and retain k+x+e+l≤q.
Write i,j for the incoming and seen bits. For each demand mask
m with low bit i and each choice of outgoing bit h, the output word is
⌊m/2⌋+8h. Keep that word if j is true or the word is nonzero.
This is the inverse of [needMask and pending](../../src/Alias29ContactsPairStep.lean)
16–19. The rank calculation already zeros demands at unavailable
positions of the short first block.

Compute P and T at follower count s by Six §2 for that demand
and output, with the two versions false and true respectively.
Use the empty projection in both versions for e+l>5, by the
same summation identity as in §2. Take these four weights.

| Demand | Tag 0 | Tag 1 | Tag 2 | Tag 3 |
|---|---:|---:|---:|---:|
| Empty | 8T | 4(P−T) | 0 | 0 |
| Nonempty | 0 | 0 | P−T | 2T |

Indeed [vectorCostEq](../../src/Uniform2754ChainRadiusProofJointShiftLightVector.lean) 186–199 and
[slicedEq](../../src/Uniform2754ChainRadiusProofJointShiftHybridWord.lean) 59–79 give the two bills. Expand
[modeWord](../../src/Uniform2754ChainRadiusProofJointShiftTags.lean) 11–15 and [upperWord](../../src/Uniform2754ChainRadiusProofJointShiftCoarseLean.lean) 10–15
by [portion](../../src/Uniform2754ChainRadiusProofJointShiftPrefix.lean) 12–13. A nonempty demand with i=0 has
a nonzero output word. Whenever i is true in the walk, j is
true as well, since the initial bits are both false and each
recursive call sets j. These observations justify testing j or
h only on the two empty-demand tags.

The packed coefficient argument of Six §2 extends to q≤9,
including separate P−T and T contributions. With R≤1445 the
absolute sum bound becomes

    16R · 16 · 9! · (128R)^9 · 16 · 16 < 2²⁰³.

Thus 256-bit fields suffice for the nonnegative coefficients.
For each tag t send its weight to the [fullStep](../../src/Uniform2754SmallDueWindow.lean)
11–13 continuation at bits (h,true) and window

    (s, a−s, x, rem, [s<a]t, tx, [rem>0]ty),    rem=min(y,q−x−a).

Multiply the resulting sum by M[e,l] and

    den(u,b)^(q−e−l) · (16·radix b)^(q−a).

The code shares continuations beginning at block 5 among widths.
The radix, projection alphabet, start position and the two
[spare coefficients](scripts/Uniform2754WorkerThreeSixInputs.py)
are then the same, and the final fee already agrees. Backward
induction proves this sharing preserves every value.

Use Six §§5–6 with q replacing six **as load only**. There are
still six prefix updates. For layers up to nine,
2·16R·(256R)^9 < 2⁵⁶⁰, and [spill](../../src/Uniform2754ChainWarmProofTraceLight.lean) 136–146
is zero. Include the carried amount once at each marked state
of the appropriate follower count. The implementation checks
the packed bounds at both reads and verifies the 192-bit mass
limit for each of the first six prescriptions. In the initial
young sum at most 2q+1≤19 such values enter. The bit width
198+14(r+y) of Six §6 therefore still suffices and is at most
324. This and the ordinary bound 16q give the 590-bit premise
of `vectorCostEq`.

At stage zero apply the final fee to the sixth prescription
directly. At stages p=1,…,6 the first block b=7−p takes the
young polynomial of [finalStage](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean) 105–109 at the
(b−1)st prescription with both bits false. At p=7 use the
binomial [finalRoot](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean) 93–95, starting at block zero
with constant polynomial one. The script evaluates this
integer and checks it vanishes. Divide by the denominators
in [finalTicket](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean) 118–130 with the deck recurrence
of Six §6 at load q. This completes the calculation by §1.

## 5. Reproduction

From the repository root, using only the standard library, run

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeWalk.py
```

A list of distinct loads may follow the filename. For each load
the script prints the policy digest, the reduced terminal checks,
the eight ceilings per width and a digest over the 24 exact
weighted fractions. Each digest line contains q, width, stage
in decimal and the reduced numerator and denominator in lowercase
hexadecimal, separated by single spaces and terminated by LF.
The last line of the complete run is

```text
total in billionths of a micro-unit 36608571
```

The SHA-256 of the full standard output is
`82882a033c1670ae67ec0f245c6f4a8151e6c9f4a9862cb567a496b1c289504c`.
Python 3.11 and 3.14 agree byte for byte. The computations use
integer or rational arithmetic throughout. The result is a paper
evaluation of the specified expressions. It supplies no Lean
certificate or replacement witness.
