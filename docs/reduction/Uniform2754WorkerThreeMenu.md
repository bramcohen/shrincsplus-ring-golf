# A menu bound for the 54 load-six ceilings

**Status.** Paper, unrefereed. Reproduced using integer arithmetic.
For the choices and rank and terminal functions specified below,
the four clauses of [Prices](../../src/Uniform2754ChainRadiusProofJointShiftLightSixSum.lean) 38–46 hold for q=6 and
[ceiling6](../../src/Uniform2754ChainRadiusProofJointShiftLightSixCeilings.lean). In particular the 24 stage bounds
of [Six](Uniform2754WorkerThreeSix.md) need no further numerical
menu assumption with these inputs. Their sum is at most
**1.217718108 µG**. Keep the other dependencies of Six and
[Warm](Uniform2754WorkerThreeWarm.md).

This is a calculation with the public definitions at `ee113a28`.
In the source, `program`, the buckets of the final rank book and
`candidate78` involve generated imports. This note specifies
the choices in §2 and evaluates the mathematical functions behind
the two tables in §§4–5. To apply the statement verbatim to a Lean
build, match the program and the table reads in that build. The
calculation makes no assertion about an unspecified choice rule or
an unchecked generated file.

## 1. Indices

Use k=w.k, A=w.x, b=6−k, f=min(2,|m|), and the indices d,m,s,r
of [Six §1](Uniform2754WorkerThreeSix.md). The size clause is
immediate. We handle `front` in §3. For `live` and `due` the
indices to price are exactly

    r ∈ {0,1,2}, f ∈ {1,2}, 2r≤k≤4, 0≤s≤k−r, 0≤A≤6−k.

Indeed s+r≤k and k+2≤6, and the due clause also requires 2r≤k.
Both clauses have d∈m. At r=0 we keep just masks with least
member d by the [first band](../../src/Uniform2754OrdinaryHistoryProbePickBandsDirect.lean) 46 and
[the due test](../../src/Alias29PartialWord.lean) 14–15. At r>0 keep every mask
containing d. The script compares the set of (r,f,k,s) keys
with the 54 keys read by [SixEntry](scripts/Uniform2754WorkerThreeSixEntry.py).
Adding A gives 216 comparisons. Section 6 explains why no bound
on the tags or on w.y,w.z is needed.

## 2. Ticket prices

[MenuGuide](scripts/Uniform2754WorkerThreeMenuGuide.py) defines
the actions. Use slot d for the first choice, 4+i for early
position i and 8+i for rear position i. An early position must
satisfy i>d, so slot 4 is unused. At positive height h and
residual r′>0, bytes 0,1,2 mean stop, draw and split with
multiplicity limit ⌈r′/h⌉ respectively. A missing byte means
stop. At height zero draw from the empty band. Set each of the
three fuel bounds to 521.

The guide uses the cost comparison in the
[Warm generator](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/generators/Uniform2754WarmMenus.py#L86-L162)
with fixed-point arithmetic and 1536 fractional bits. In choosing
a draw or split it uses a score (2a·q+3b′·2049)/(2048·2049)
for a ticket with first two fee fields a,b′ below. This score
only selects an action. The bounds use the integer recursion
for that action. First choices share one guide for both widths.

### Heights and fees

At depth j put H=512/2^j. Use the length of the intersection
of [(2x−1)H,(2x+1)H] with the indicated interval, less a debit.
Keep only positive results v and group x by (j,v).

* For the first choice take 1≤j≤8, 0≤x<2^j, debit 2 and
  interval [0,512] or [512,768] for the near or far branch.
  The two fees in units of 1/1024 are 1024 times the count
  of x and 2^j · (1+1[the group contains zero]). Zero occurs exactly on the near branch at v=H−2.
  The far branch also has a depth-zero anchor with fees (1024,2).
  See [firstMenu and anchor](../../src/Uniform2754ChainRimStarts.lean) 42–46,
  [allowed depths](../../src/Uniform2754OrdinaryHistoryDrawRate.lean) 16–20 and
  [reused fees](../../src/Uniform2754OrdinaryHistoryDrawFee.lean) 15–17.
  The near [amount](../../src/Alias29WaveExcess.lean) is at 9–11.
  For [strip offsets](../../src/Uniform2754OrdinaryShiftClub.lean)
  8 the lower limit is 1. Adding x=0 on the far branch contributes
  no positive length.
* For any later slot use date t=25+slot, J=8 through t=34 and
  J=7 afterwards. Take 0≤j≤J, 0≤x≤⌊2^j/2⌋, interval [0,512],
  debit δ=2^(9−J). These are the [catalogue](../../src/Uniform2754OrdinaryHistorySlot.lean) 47–52
  and [credit](../../src/Alias29PinWideChoose.lean) 33. At a positive v, the
  catalogue has a single ticket for the whole group. Its
  [offsets](../../src/Alias29PinFlexSelect.lean) 12–13 use
  the debit 2 before conversion to credit v. The
  unflagged fee is again 1024 times its size. The flagged fee
  is 2^(10+j−min(44−t,L)) with L=9 if v=H−δ and 10 otherwise.
  Indeed the former case contains offset zero. Use
  [earlyUnit](../../src/Uniform2754ChainRimOwners.lean) 20–21 and [lateUnit](../../src/Uniform2754ChainRimShared.lean) 17–18
  with [lag 9](../../src/Alias29PinFlexDelay.lean) 14 and [lag 10](../../src/Uniform2754OrdinaryDelay.lean) 13.

Sum these fields by v. To get the additional two fields for
fresh helpers, multiply each group's two fields by its own
weight **before** adding. The weight vanishes for slots below 8.
Otherwise set age=t+j−29 and use minimum age m₀=9 for r=0,
m₀=8 for r>0. The weight is zero for age<m₀ and
2^max(0,11−max(m₀,age−3)) otherwise. This is
[slotUnits](../../src/Uniform2754ChainRimRelease.lean) 53–54 with [firstCharge](../../src/Alias29PinTariff.lean)
7–9, as used in [fresh](../../src/Uniform2754ChainRimFees.lean) 39–43 and [endPair](../../src/Uniform2754ChainRimDuplex.lean)
262–263. The division by 2048 cancels the extra factor 2048
in [cif](../../src/Uniform2754ChainRimStack.lean) 28–30. All four fields are integral after
scaling.

### Residuals

Write W(n,w) for [window](../../src/Alias29WaveSpan.lean) 9–12 with [cap6](../../src/Uniform2754OrdinaryGapLimits.lean)
and [bound](../../src/Alias29WaveStats.lean) 6. The first residual at position d,
count k and parameter μ is

    w − W(7−d,w) − 2q − k(2^(d+1)−2) − μ·2^(d+1)

for widths w=512,256 respectively. Clip each residual to zero.
Use [need](../../src/Uniform2754OrdinaryTwoFees.lean) 12 and [initialRows4](../../src/Uniform2754ChainRadiusProofJointShiftFront.lean) 82–86.
For a subsequent date t set i=(t−1) mod 4 and let

    J′ = 8                                           if t≤34,
         min(7,8−i+1[n≤10]+1[n≤5])                   otherwise,
    δ′ = 2^(9−J′),
    U = ⌈W(35−t,1024)/2⌉                             if t≤34,
        W(1,512)                                     if t=35,
        0                                            if t=36,
    I(t,n) = max(0,512−U−qδ′−n·max(0,2^(i+1)−δ′)).

These are [invoice](../../src/Alias29PinWideChoose.lean) 13–21,
[longGoal](../../src/Alias29WaveLongScore.lean) 28–29 and
[threshold](../../src/Alias29WaveWitness.lean) 9. In particular at t=36 the
[residual](../../src/Alias29WaveExcess.lean) 27 vanishes. J′ is used in the
invoice. The catalogue still uses J of §2.

* For each i>d in m use max(0,I(29+i,q)−μ·2^(i+1)).
  This expands [stackFees4](../../src/Uniform2754ChainRadiusProofJointShiftFront.lean) 54–58.
* For each i in the rear mask v use min I(33+i,n) over
  0≤n≤q. When v is {2} or {3}, replace q in this upper
  limit by s+p, where p is the number entering in §6.
  By §3 only D≥2 contributes, so s+p≤4. Thus
  [compressed](../../src/Uniform2754ChainRadiusProofWide.lean) 167–177 and [lateClass](../../src/Uniform2754ChainRimFeature.lean)
  122–123 both keep s+p. See [floorDue](../../src/Uniform2754OrdinaryHistoryEvery.lean) 35–37
  and [finalRows4](../../src/Uniform2754ChainRadiusProofJointShiftBack.lean) 136–149.

## 3. Integer recursion and the front test

[MenuRows](scripts/Uniform2754WorkerThreeMenuRows.py) stores a
coefficient at (n,i,h) for n tickets, i fresh and h flagged.
All exponents are nonnegative. Terms with n>q can be discarded
because every step preserves or raises n. Start with one at
(0,0,0). For fees (a,b′,c,e) and pad T, apply [push](../../src/Uniform2754ChainRimTickets.lean)
72–77 by raising n once and adding the following terms.

| Increment in (i,h) | Factor |
|---|---:|
| (0,0) | max(a,T b′) |
| (0,1) | b′ |
| (1,0) | max(c,T e) |
| (1,1) | e |

The first and early pad is 170 for the short region. For the
big flag use [bigReserve](../../src/Uniform2754ChainRimOrder.lean) 14 instead. Rear pads are
104 or the big reserve, except that an input of degree zero uses
12. These follow from [advanceCost](../../src/Uniform2754ChainRimStack.lean) 35–46,
[rateTicket](../../src/Uniform2754ChainRimFeature.lean) 233–234 and [rateTicket4](../../src/Uniform2754ChainRadiusProofJointShiftBack.lean) 47–48.

Set P=2^32 by [Scale](../../src/Uniform2754ChainRimScale.lean) 22–24. The script implements
[cook](../../src/Uniform2754ChainRimCook.lean) 46–58 using the following rules.

* Stop or zero residual returns the input.
* Draw sums over positive heights v through the current height.
  Recurse at the same height with residual reduced by v. Push
  once for v and multiply by ⌈P min(v,r′)/r′⌉.
* A split at h sums over j=0,…,⌈r′/h⌉. Recurse at the next
  lower height with residual reduced by jh. Push j times for h
  and multiply by ⌈P^j/j!⌉. Terms with j>q vanish.
* With no positive height and positive residual the sum is empty.

The positive heights for the first choice are 254,126,62,30,14,6,2.
At J=8 the later list adds 510 at its head. At J=7 the list is
508,252,124,60,28,12,4. These follow by the interval lengths of
§2 and agree with [levels](../../src/Uniform2754OrdinaryGuarded.lean) 11–12 and
[Draws](../../src/Uniform2754OrdinaryHistoryDraws.lean) 55–62. They are exactly the bands and lower
heights in [Bake](../../src/Uniform2754ChainRimBake.lean) 94–105. The residual starts at most
512. Each call either decreases it or drops a positive height,
of which there are at most eight. Hence a remaining positive
residual at height zero is evaluated with fuel at least one.
No fuel cutoff intervenes.

For a fixed pad the recursion is convolution by its value on
the constant one. This follows by induction since a push then
multiplies by a fixed polynomial and all sums are linear. For
the rear process the slots in reverse order starting with the
last. Split the suffix by zero or positive degree. A positive
suffix forces the regular pad throughout. At zero suffix the
first push uses 12 and every later push has positive input.
This justifies multiplying by the corresponding polynomial
on each half. See [iLayer](../../src/Uniform2754ChainRimStack.lean) 74–81 and
[menuSlots](../../src/Uniform2754ChainRimLateRows.lean) 66.

For the first slot sum the near result and the far result with
an anchor push and factor P. For r=0 take μ=0 by
[Stack](../../src/Uniform2754ChainRimStack.lean) 94–105 and 122–126. For r>0 take the
coefficientwise maximum over r≤μ≤min(2r,k) **after** multiplying
by the early suffix for the same μ, by [groupInitial](../../src/Uniform2754ChainRadiusProofJointShiftGroup.lean)
37–39. In both cases the suffix uses precisely i>d in m by
[earlySlots](../../src/Uniform2754OrdinaryHistoryProbePickMenus.lean) 25 and [suffix](../../src/Uniform2754OrdinaryHistoryRemaining.lean) 27.

The first choice alone has no degree below 2 for all
4 · 2 · Σ_(k=0)^6 (k+1) = 224 choices of d, pad flag, k and
0≤μ≤k. The script checks this directly. All subsequent operations
preserve that lower bound and the front has no fresh variable.
This proves [emptyFront](../../src/Uniform2754ChainRadiusProofJointShiftLightTrial.lean) 42–45 for every requested m
and b, including b≥6 where the count is zero. It also makes all
contractions at D<2 vanish, since §5 has D at least the front
degree.

## 4. Last rank book

Use [MenuRank](scripts/Uniform2754WorkerThreeMenuRank.py).
Take the last alphabet with multiplicities, R=2025. For a fixed
target word write L(S) for the count strictly below it on every
coordinate of S. Use the prefix sums of
[Six §2](Uniform2754WorkerThreeSix.md). For each subset I of
the four positions define linear polynomials in X by

    C = Σ_{j∉I} 2^(3−j) L(I ∩ [0,j)) + X L(I),
    E_i = 16R · 1[i∉I] + 16 L(I ∩ {i})
        + Σ_{i<j<4, j∉I} 2^(4+i−j) L(I ∩ (i,j))
        + X · 2^(i+1) L(I ∩ (i,4)),
    U = E_0+E_1+E_2+E_3,    V = E_2+E_3.

These are the three lines for [quickProfile](../../src/Uniform2754ChainRimQuick.lean) 16–18,
39–42, 48–53 and 66–68 at (16,8,1). To see this, project the
target using [testRank](../../src/Alias29ContactsPairSigns.lean) 12–13. A visit
at j<4 requires j∉I. An interval from l to h tests just
I ∩ [l,h) by [RankProbe](../../src/Alias29ContactsPairRankProbe.lean) 12–18.
The [run lists](../../src/Alias29ContactsProfile.lean) 47–52 and
[menu](../../src/Alias29ContactsPairAdvance.lean) 8–10 have one initial run for
each end j=0,…,4. The end 4 follows the target. For a pending
helper chosen to enter, [gate](../../src/Uniform2754OrdinaryHistoryProbePickBandsLine.lean) 22–23
removes the dark run and in the late case requires i≥2.
At each allowed i the visit and send give the first two
terms of E_i. Joining from i+1 until j gives the other terms,
using the multiplicities in [atom](../../src/Alias29ContactsRun.lean) 31–39.
The boost is one. The same expressions occur in
[the Warm rank generator](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/generators/Uniform2754WarmBooks.py#L49-L69).

Write p for entrants, t for the hot entrants of §6 and y for t
on a quiet row or max(0,t−1) otherwise. Sum C^s U^(p−y) V^y over
the target words, keeping the coefficient of X^j in Z(I,j).
Projection lets us group equal target restrictions with their
multiplicities. For each v,j the rank used in the price is

    Z′(v,j) = Σ_{I⊇v} (−1)^(|I|−|v|) Z(I,j),
    rank(v,j) = ⌈2^500 max(0,Z′(v,j)) / (R (16R)^(s+p) 4096^p)⌉.

Indeed [Pack.price](../../src/Uniform2754ChainRimPack.lean) 57–60 contributes the common factor
binom(s+p,y) binom(s+p−y,p−y) across I. It cancels the identical
factor in [unitScale](../../src/Uniform2754ChainRimSigned.lean) 47–49 before upward rounding.
The supersets and signs are [signedAt](../../src/Uniform2754ChainRimSigned.lean) 30–45.
Subtract the adjacent upper entry on each of four axes before
taking the positive part. This gives
[finalCost](../../src/Uniform2754ChainRimBook.lean) 50–51, 62 and 78–79 with the catalogue
of [Hist](../../src/Uniform2754ChainRimHist.lean) 33–43 evaluated by its defining lines.
The replacement for a stored catalogue is exact whenever
the bucket rows and frequencies satisfy [Good](../../src/Uniform2754ChainRimBook.lean) 19–32.

The program checks C(1)≤16R and U(1),V(1)≤16R · 4096.
Consequently evaluation at 2^256 separates coefficients, since
R(16R)^(s+p)4096^p < 2^256 for s+p≤6. The same bound with
the additional binomial factors is below 2^560, as required
for the original packet. All component counts fit before
packing since the single-coordinate counts are at most R and
the explicit formulas above have total multipliers below 4096.

## 5. Contraction of two rows

Take the pointwise maximum of the §3 front coefficients over
the allowed d,m for (r,f,k). Separately take the maximum of
rear coefficients over v with fixed g=|v| for each r and s+p.
Either maximum can combine different witnesses at different
indices. All operations below are monotone in these two rows
after the signed rank calculation of §4.

Write F(n,0,h) and H(e,a,l) for the two maxima. Only the short
[region](../../src/Uniform2754ChainRimQuote.lean) 189–196 can contribute. Indeed the front degree
n is bounded by D and the rear degree e by D+a≤q, with D≤q−k
and a≤k−s. Hence both are ≤6, and the short flag is false for
`big`. For each such pair and 0≤i≤min(h,e−a) add

    F(n,0,h) H(e,a,l) binom(h,i) (e−a)↓i · 2^(42(2q−n−e))

to B_g(D,a,u) at D=n+e−a−i, u=h−i+l. Here b↓i is the falling
factorial. Keep D≤q−k and u≤q. This is the change of variables
from [sparseCell](../../src/Uniform2754ChainWarmProofPrune.lean) 26–33. In the reverse direction
e=D−n+a+i and l=u−(h−i). The weights are [leftWeight and rightWeight](../../src/Uniform2754ChainRimFeature.lean) 81–85 and [raiseTicket](../../src/Uniform2754ChainWarmProofInteger.lean) 35,
since 1024P=2^42. The conditions i≤h, i≤e−a imply n≤D,
and h≤n, l≤e imply u≤D+a. This proves the claimed bound on
[integerGroup](../../src/Uniform2754ChainRadiusProofJointSparse.lean) 29–33 and
[integerGroupG](../../src/Uniform2754ChainRadiusProofJointShiftGroupDigits.lean) 37–41, including D<2.

For fixed p,t,D and number z of hot tickets put

    recent = k+p+A−t−j,
    e₀ = max(0,recent−z−a),    N = max(q−j−D−a,e₀).

Indeed [coords](../../src/Uniform2754ChainRadiusProofJointHistory.lean) 35–37 has count and shared both p
and age t. Thus [neutral](../../src/Uniform2754ChainRadiusProofJointShare.lean) 28–30 and
[compressed](../../src/Uniform2754ChainRadiusProofWide.lean) 167–177 have extra k−s, dark q−j,
active j and the displayed recent. We have j≤s+p. By §6,
p−t+D−z≤q−k−A. It follows that recent−z≤q−j−D, hence
j+u+N≤q since u≤D+a and j+D+a≤s+p+D+k−s≤q.

Let M be the denominator D of
[Moments](Uniform2754WorkerThreeMoments.md) and let T_j(u)
be M times its terminal price at (j,u). Define

    S(0,e₀,u) = T_j(u),
    S(N+1,e₀,u) = 2048 S(N,e′,u) + (8 if e₀>0 else 1) S(N,e′,u+1),
    e′ = max(0,e₀−1).

The preceding inequalities justify using only the degree-six
triangle. By [Sparse](../../src/Uniform2754ChainRadiusProofJointSparse.lean) 129–132, 160–162, 185–194,
211–220 and 247–251, and [GroupDigits](../../src/Uniform2754ChainRadiusProofJointShiftGroupDigits.lean) 76–82, 109–113,
an upper bound for the unrounded numerator is

    W = Σ_{v,j} rank(v,j) D! Σ_{a=0}^{k−s} Σ_u
        B_|v|(D,a,u) (k−s)↓a S(N,e₀,u) 2048^(4q−D−a−N).

Sum over j=0,…,s+p, with S and the lengths local to the
summand. We can sum the already rounded rank over masks of
each size because the row bound is common to them. Set G=10^6 ·
2^320 and round only after summing W,

    fee = ⌈G W / (2^500 · 2^(84q) · M · 2048^(4q))⌉.

This is [topDiv and basicWords](../../src/Uniform2754ChainRadiusProofJointOwnerUnmuted.lean) 30, 42–44 and
[groupWords](../../src/Uniform2754ChainRadiusProofJointShiftGroupPaid.lean) 57–59 with the indicated upper rows,
as selected by [chosenFees](../../src/Uniform2754ChainRadiusProofJointShiftLite.lean) 38–39.

## 6. The window bound

Expand [cached](../../src/Uniform2754ChainRadiusProofJointShiftLightContract.lean) 62–63 using
[splitLanes](../../src/Uniform2754ChainRadiusProofJointShiftLightSplitMenu.lean) 78–95 with b=6−k and A=w.x.
The charge at p,t,D,z uses one cold coefficient at (p−t,D−z)
and one of two hot coefficients at (t,z). The summation is

    Σ cold(p−t,D−z) · (hot(t,z) fee(false) + quiet(t,z) fee(true))

over p≤b, 0≤t≤p, t≤A, p−t≤b−A, D≤b−p and z≤D.
Use [admissibleAges](../../src/Uniform2754ChainRadiusProofJointShare.lean) 39–40. By §§3 and 5, D<2
contributes zero. For all larger D we may use the upper fee
of §5.

Here are coefficient bounds applicable to every such window.
For a list of weights c_i define the full polynomial

    ∏_i (1 + c_i X + c_i Y).

Use the coefficient at the indicated powers of (X,Y).
For the quiet polynomial omit the X term of every factor of
weight 8. The implementation uses the following three maxima.

* Cold. Take b−A factors, all of weight 2 except at most two of
  weight 4 and at most two of weight 8. Maximize the full coefficient.
* Quiet. Take A factors with at most one each of weights 4 and 8,
  the rest of weight 2. Maximize the quiet coefficient.
* Hot. Use the same choices as quiet. For each choice subtract
  its quiet coefficient from its full one **before** maximizing.

To justify these steps use [Choice](../../src/Uniform2754ChainRadiusProofJointShiftLightChoice.lean) 62–72 and
[coldBound and hotBound](../../src/Uniform2754ChainRadiusProofJointShiftLightSixFees.lean) 35–90. The cold list has
the three multiplicities of [SixLanes](../../src/Uniform2754ChainRadiusProofJointShiftLightSixLanes.lean) 50–51, with
two flag bits for each exception. The two near bits in
[decode](../../src/Uniform2754ChainRadiusProofTenCaps.lean) 192–203 give the hot counts after
[hotGroups](../../src/Uniform2754ChainRadiusProofJointPair.lean) 61–65. In [quietGroups](../../src/Uniform2754ChainRadiusProofJointQuiet.lean) 75–76
only the entry coefficient of the weight-8 group changes to
zero. Thus these are upper bounds also when the admissible
choices depend on the tags, w.y or w.z. The argument does not
enumerate those fields.

For [laneWord](../../src/Uniform2754ChainRadiusProofJointOwner22.lean) 29–30 the entry lane is set to 1,
and the weight term has exponent 29 by [jointPack](../../src/Uniform2754ChainRadiusProofJointGroup.lean)
41–47. Substitute X=2^128 and Y=X^29. Entry exponents are
at most six, and the sum of coefficients is at most 17^6<2^128.
Thus the digit at i+29j is the required coefficient at (i,j).
All coefficients have total degree at most the number of factors.
Taking the Cartesian product of the cold and hot supports covers
every nonzero summand exactly once for each boolean, via
p=(p−t)+t and D=(D−z)+z. In particular p−t+D−z≤b−A, as used
in §5.

## 7. Check

Run the [reproducer](scripts/Uniform2754WorkerThreeMenu.py)
from this directory with assertions enabled.

```sh
python3 -IB scripts/Uniform2754WorkerThreeMenu.py
```

The computation reads the 54 ceilings including the floor on
the grid of Six §1. It checks all 216 integer inequalities.
Of these 198 have a positive left side. The largest ratio is
at (r,f,k,s,A)=(1,2,4,3,1), and is at most 999998/1000000.
Together with the front check, this proves all the claims in §1
for the inputs specified above.

The policy digest covers 41,984 single bytes in slot order
0,…,11 skipping 4, then decreasing positive height and increasing
residual from 1 through 512. The counts for stop, draw and split
are 11,191, 4,831 and 25,962. The price digest covers ASCII lines
`r f k s A price ceiling` sorted on the first five fields with
single spaces and one LF at the end of each line.

```text
policy 91cdd4178a7d479b3e23f82e001cf4a7427d63ba2a8b875510c070f4d041d232
prices 58abf43904f703fd1f544a3d7eeb02c6ce274ca65464a15554267c2abec368e4
```
