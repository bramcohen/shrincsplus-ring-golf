# Direct joint retain with one extra price at load 27

The 26 direct ceilings sum to **1016.442277 µG**. This leaves
**119.557723 µG** for the natural terminal sum under F = 1136,
before the single fee of 123/1000 µG. The [integer replay](scripts/Uniform2754WorkerThreeRetainSat2752.py)
uses `--refine27`. The comparisons with the Lean functions remain
conditional on the source proofs below. Kernel timings are open.

At every terminal index i, divide the price by 128^i before taking
a maximum over the tail. Keep indices 0 through 3 and a tail from
4, except at load 27. There, keep index 4 separately and start
the tail at 5. This one extra coordinate saves 7.322443 µG. The
two offset scans keep both original minima.

**Correction to the combined budget.** The previous calculation
used 105.096406426 µG from the original Walk rows. Its admission
rule differs from [RefinedGate](../../src/Uniform2754ChainRadiusProofPalette.lean),
which supplies both [incomingWord](../../src/Uniform2754ChainRadiusProofJointShiftAge.lean)
and [rowWeight](../../src/Uniform2754ChainRadiusProofJointShiftRow.lean).
The direct computation here has its own offset transitions. It
does not use either of those Walk polynomials. The five-coordinate
direct sum of 1023.764720 µG still follows under its original
hypotheses. The previous combined budget needs replacement.

## 1. Statement and proposed port

Use the definitions of `zRow`, `jointTable` and `WalkRows` in
[RetainJointPort](RetainJointPort2752.md). Keep the original unit 2^500,
[books](../../src/Uniform2754ChainRimBooks.lean) and
[sharedRaw](../../src/Uniform2754ChainRimWarmMasks.lean). Assume the
forward expansion and the identification of the integer inputs in
[RetainDelta](RetainDelta2752.md#forward-expansion), as specified below.
The replay uses integer arithmetic after it clears the width weights.

For load q = t.val + 1 in 3 through 28, let Z(q) be the integer in §5.
Sections 2 through 5 give

    zRow t ≤ Z(q) / 2^544 ≤ satCap t.

The second inequality uses the finite comparisons in §6. The following
terms specify replacement goals in the proposed `Joint2752` namespace.
Use these ceilings as replacement goals for [row Z](LeanRemaining2752.md).
The old dyadic targets remain unproved by this calculation.

```lean
def satTicks : List ℕ :=
  [0, 0, 3, 103, 1497, 12227, 67343,
   275945, 895808, 2366613, 5361625, 10753856, 18928033, 30928771,
   43906540, 55992862, 65939025, 76506657, 82290358, 87329921, 88678414,
   86964978, 75824646, 70809676, 66968764, 49756330, 53121805, 42760477]

def satCap (t : Fin 28) : ℚ := (satTicks.getD t.val 0 : ℚ) / 10^6

def SatRows : Prop := ∀ t : Fin 28, 3 ≤ t.val + 1 → zRow t ≤ satCap t

theorem satSum : (∑ t, satCap t) = 1016442277 / 10^6 := by
  decide +kernel
```

For `directOfRows`, replace `JointRows`, `zCap` and `zSum` together.
The first two loads vanish by [accountRate](../../src/Uniform2754ChainRimOffsetAction.lean).
The other 26 bounds give `directPrice (2^500) jointTable ≤ 1016442277 / 10^6`.
One sufficient **separate** terminal input is the original allowance of
[Warm](Uniform2754WorkerThreeWarm.md), namely
`dutyPrice (naturalDeck gridUnit) ≤ 117578906 / 10^6`.
With the three paid comparisons at loads 3–5 totaling 1.382519568 µG,
this permits 116.196386432 µG across loads 6–28. A port using
`terminalOfRows` must replace the corresponding entries of
`terminalTicks`, their sum and the hypotheses of `WalkRows` together.

Apply [retain_natural](../../src/Uniform2752LocalFourM1.lean) with
the positive unit 2^500. The arithmetic before the separate fee is

    1016442277 + 117578906 = 1134021183 ≤ 1136 · 10^6.

This leaves 1.978817 µG and gives a bound of 1136 + 123/1000
on the sum of `retainedAt` under the two inputs. The terminal input still needs a separate proof.

For the direct comparison at load 27, replace the former ceiling
60444248 by 53121805. The new numerator at denominator 2^544 is

    0x351f2e9ab4bd429fa28645e8eeacf107a497a3503fee7f936b6c7d24d5a5338791ab2dcb1622e93118f6a81602df6b143a3088e11c42300000000000000000000000000000

The other 25 numerators are unchanged. The proof can use one
variable cutoff throughout §§4–5 and specialize it at each load.

## 2. Positive inputs through step six

At shift e an integer x represents x / 2^e. Use a ceiling on each
specified output. All later sums, maxima and products of these values
are monotone. In particular, take a signed difference **before** rounding
its positive part.

Start with [rootMix](../../src/Uniform2754OrdinaryHistoryProbePickBandsWell.lean),
`entry` and `sweep`. At each width u use
[weight](scripts/Uniform2754WorkerThreeSixInputs.py), including 10^6,
and the two root charges in [TraceLight](../../src/Uniform2754ChainWarmProofTraceLight.lean).
The positive initial lit count is r. At step one only the q−r free
positions can activate. For n of them, the product of the root mass
and the activation coefficient is

    choose(q,r) choose(q−r,n) (u−1)^(q−r−n) u^n / u^q.

Multiply by the width weight, the root charge at shift 500 and the
step one lane. Use the actual book for u in 16, 32, 64. Pool by output
state before rounding to shift 32. The common denominator uses 64^q
and the least common multiple of the weight denominators.

For steps one through seven, set K = k+n for k lit positions and n
activations, with t from age two. Keep n ≤ 25. For the output j and
mask m use [SixRank.book](scripts/Uniform2754WorkerThreeSixRank.py)
with the three exponents K−n, n−t, t. Invert the supersets of m
on each coefficient. Let the signed results be x for phase zero and
y for phase two. For radix R = 255 at one and 1445 thereafter set

    den = R (16 R)^K 4096^n,
    false = max(0,x) / den,
    true  = max(0,y−x) / (2 den) if j < K, and zero otherwise.

Round both charges up at shift 32+8n. This gives the same ceilings as
taking [splitPrice](../../src/Uniform2754ChainRimBook.lean) at shift 500
and rounding upward again at the coarser precision. Indeed 32+8n ≤ 232 < 500,
and ceil(ceil(x)/D) = ceil(x/D) for every positive integer D.
The exponent calculation cancels the multinomial in
[unitScale](../../src/Uniform2754ChainRimSigned.lean).
For the positive expansion the sum of each linear form's coefficients
is below 2^19 and each frequency sum is below 2^16. Thus
19·28+16 < 560 bits suffice before unpacking and signed inversion.

Write the state as (k,i,g,c₀,f,m₀,h₀), with ages one through three
i,g,c₀ and marks f,m₀,h₀. A group of N positions with J marks gives
weight

    P(N,J;t,w) = choose(J,w) choose(N−J,t−w) 4^w 2^(t−w)

for t activations including w marks. This is
[dualScan](../../src/Uniform2754OrdinaryHistoryProbePickBandsMarkedRates.lean).
Only feasible selections enter any sum below. Use the empty mask
through six. From step two the books agree. Use 16/15, 31/30, 481/480,
1, 1 for the five successive free rates as in
[early transitions](RetainGrouped2752.md#early-transitions).
Each rate bounds [current](../../src/Uniform2754ChainRimAction.lean)
at all three widths.

Take P(g,m₀;t,w) and the coefficient of degree n−t in

    (1+4z)^h₀ (1+2z)^(c₀−h₀) (1+Rz)^(q−k−i−g−c₀),

where R now denotes the free rate. Send the product times the input
weight and lane to (j,K−j,i,g−t,flag,f,m₀−w). For R = a/r multiply
the polynomial by r^q and the lane integer by 2^(8(25−n)).
Round the sum at each destination upward by division by r^q 2^232.
The state grid stays at shift 32. Call the integer distribution
entering step seven W.

## 3. Keep the two offset scans

At step seven [first](../../src/Uniform2754OrdinaryHistoryProbePickBandsDirect.lean)
partitions masks m = 1 through 15 by their least set bit. Indeed
[missing](../../src/Alias29PartialRank.lean) requires the bit and
[due](../../src/Alias29PartialWord.lean) with incoming false excludes
every earlier bit by [needMask](../../src/Alias29ContactsPairStep.lean).
Let ε be true when the least set bit is 0 or 1. For fixed K,n,j,m let A be
the maximum over t of the **sum** of the two rounded step seven
charges. The new flag is age one at step eight. It affects neither
that scan nor the final cell.

At step eight put h = j+b, with b ≤ 25 activations. For each last
mask v, output C and age two count t₈, use
[MenuRank](scripts/Uniform2754WorkerThreeMenuRank.py) at shift 500.
At each output C take the maximum over 0 ≤ t₈ ≤ b. Sum these
maxima by c = min(C,6), then round each sum up once at shift
32+8b to get D(h,b,c,v). The c = 6 column is zero for h < 6.
For C ≥ 6, [saturated](../../src/Uniform2754ChainRimWarmKernel.lean)
gives the same pulse for every choice of sleeper counts. Hence
this sum bounds the cost of each choice of t₈. The two maxima
for A and D preserve the inequality for nonnegative continuations.

### Older positions

Define the polynomial

    P₀(N,Y,J) = (1+4z)^J (1+2z)^(Y−J) (1+z)^(N−Y).

Expand [Offset.planned](../../src/Uniform2754ChainRimOffset.lean) at
seven. Select t positions with w marks from age two and x with y
marks from age three. Select e of the F₀ = q−k−i−g−c₀ free positions.
Multiply W by

    P(g,m₀;t,w) P(c₀,h₀;x,y) choose(F₀,e).

Keep n = t+x+e ≤ 25 and set K = k+n. Among N = q−K−i older positions
there are U = g−t new age three positions with M = m₀−w marks.
For ε true put (V,H) = (c₀−x,h₀−y). Otherwise put (V,H) = (0,0).
This changes only the two terms in
[oldBound](../../src/Uniform2754ChainRimAges.lean). It keeps N fixed.

At eight choose t′ positions with w′ marks from U and a₀ from N−U.
The latter have unit rate, including the previous age three positions.
Put b₀ = t′+a₀. The two minima of
[terminal](../../src/Uniform2754ChainRimOffsetTerminal.lean) are

    Y = min(N−b₀,U−t′+V),    J = min(Y,M−w′+H).

For p₀ assignment picks the additional multiplier is

    P(U,M;t′,w′) choose(N−U,a₀) [z^p₀] P₀(N−b₀,Y,J).

The previous counts V,H remain in these minima even when some of
their positions activated at unit rate. No deletion estimate is needed.
The common factor 2048^(−p₀) enters in §4.

### Age one and the b index

The i positions of age one at seven become age two at eight.
Let l survive both eight and the assignment. Put r = i−l and let
t₈ of the r selected positions go to eight. For a fixed selected
subset each marked position contributes 4 and each ordinary position
contributes 2, whichever of the two events selected it. Thus the
remaining multiplier is

    [z^r] P₀(i,i,f) choose(r,t₈).

Equivalently, expand the two choices for a rate w as 1+wz(B+1).
This identity uses the maximum over t₈ in D. The assignment denominator
still depends on the event. Set

    b = b₀+t₈,    p = p₀+r−t₈,    d = b+p.

Let G(K,n,ε,d,l,b) be the sum of the preceding weighted terms,
including W and excluding A and D. The factor choose(d,b) of
[RetainGrouped](RetainGrouped2752.md#one-choice-three-destinations)
is absent. The two scans already count the choices.

The replay stores b as the digit in base B = 2^512. At fixed b₀+p₀
the older multiplier carries B^b₀. Multiplication by
`(B+1)^r` implements the age one split. Store the sum at d = b₀+p₀+r.
Digits above 25 can be discarded after multiplication.

For a fixed state and mask class the sum over choices at eight and
assignment is at most 9^N for the older positions. Indeed for b₀ picks
it is at most choose(N,b₀) 4^b₀ 5^(N−b₀). This uses only the largest
assignment rate, even with both minima. Including seven gives
(4+9)^(q−k−i), and age one adds at most 9^i. The replay checks
∑ W < 2^128 and A < 2^34. Even after multiplying by A, aligning
the lane and summing over first masks, every digit is bounded by

    2^128 · 13^28 · 15 · 2^(34+200) < 2^470 < B.

The same estimate covers partial sums because all terms are
nonnegative. The individual unweighted factors satisfy the same
bound directly. A port can keep b as a separate index and omit this
packing proof.

For fixed K,j,d,b let a = K−j, h = j+b, p = d−b and L = q−K−d.
Use 0 ≤ d ≤ q−K, 0 ≤ b ≤ min(25,d), 0 ≤ l ≤ L. For each first mask
m form the left weight at shift 32 by

    u_l = ceil(∑_n 2^(8(25−n)) A(K,n,j,m) G(K,n,ε(m),d,l,b) / 2^232).

If K ≥ 5 or h ≥ 6, use the coarse fee in §4. In this case sum the
numerators over m before the ceiling, with the appropriate ε for
each m. Sum D over v without any further rounding. Otherwise keep
each of the 15 by 16 pairs of masks separate.

## 4. Saturate after menu selection

In §§4–6 let J denote the cutoff, 5 at q = 27 and 4 elsewhere.
Write κ(i) = min(i,J).
The identity κ(i+j) = κ(κ(i)+κ(j)) gives the multiplication rule
X^(J+1) = X^J for J+1 nonnegative coefficients.
Use the [positive differences](Uniform2754WorkerThreeMoments.md)
through degree 28. For each c ≤ min(6,q) and t = 0,…,J define

    τ(c,t) = max_{0≤i≤q−c, κ(i)=t} ceil(2^74 price(c,i) / 128^i).

An empty maximum is zero. At c = 6 use the pulse with value one at
zero and zero elsewhere. For every valid i we have

    price(c,i) ≤ 128^i τ(c,κ(i)) / 2^74.

### A short source check for the price

For J = 4 and c < 6 the 159 comparisons use 33 entries. In the
last column use the value at i = 4, with three updates below.

| c | 0 | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 3438423764 | 63014509466 | 156860672470 |
| 1 | 1677947044511 | 22982757455361 | 43898386708597 | 38321665834487 | 17807503639675 |
| 2 | 929214704094128 | 1084155156221748 | 690323267056195 | 233218883525518 | 66442850476344 |
| 3 | 6179507383948895 | 4485041137198692 | 2035467021269795 | 522229943863870 | 121074955892389 |
| 4 | 17615255650443319 | 10296885173093622 | 3817014247812000 | 846443938051513 | 174205580171793 |
| 5 | 36172147344257736 | 18465630152022007 | 5931696417496014 | 1189266478986796 | 224964046775518 |

Define π(c,i) by reading column κ(i). For c = 0 replace the last
column by 233772831007 at i = 5, by 266156223913 from i = 6 through
26, and by 489839481785 from i = 27. For every fixed c, the last
column is nondecreasing. To obtain τ(c,t), use zero when t > q−c.
Otherwise use π(c,t) for t < 4 and π(c,q−c) at four.

At q = 27 use the column for i = 4 as printed. The new tail
column at i = 5 is as follows.

| c | 0 | 1 | 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|---:|---:|
| τ(c,5) | 489839481785 | 8544169589176 | 21538703933111 | 30980083783107 | 38141661748736 | 43786251325371 |

Only five extra constants are needed. At c = 0 the record at
i = 27 already appears above. For one test covering both cutoffs
use the original π for c = 0. For 1 ≤ c ≤ 5 use the new last
column at every i ≥ 5, keeping all earlier columns. Each new value
is below its row's entry at four. These 159 tighter comparisons
also imply the old comparisons. At q = 27 they give the displayed
six-coordinate price bound directly.

For a direct proof against the installed [price](../../src/Uniform2754ChainRimBridge.lean),
check the following on 0 ≤ c < 6 and 0 ≤ i ≤ 28−c.

    2^74 · ChainRim.nums c i ≤ denominator 0 · 128^i · π′(c,i).

Here π′ includes the five replacements just described and
[denominator 0](../../src/Uniform2754RimArithmeticDef.lean) is
(1020 · 32400²)^79. The pulse follows by definition. These inequalities
and the recorded maxima suffice for the upper bound. They
avoid equality of the entire `candidate78` triangle. The replay
computes the table from the mathematical moments. The comparisons
with `nums` on the installed table remain open.

### Ticket coefficients

Keep the [menu guide](scripts/Uniform2754WorkerThreeMenuGuide.py) and
the two [ticket recurrences](scripts/Uniform2754WorkerThreeMenuRows.py).
For a front degree n let x(n,j) be the ticket integer at front index j.
For a rear degree e let z(e,s,u) denote the integer with s marks and
index u. Their denominators are 2^(42n) and 2^(42e+11s) by
[factor](../../src/Uniform2754ChainRimTickets.lean). The initial
front mark count is zero. The radius is two. Use the original
ceilings for a draw and a repetition. The replay shares capacities
at each slot. Descending Horner evaluation for repetitions is exact
because a push is additive even when the pad for degree zero differs.
Truncation above q is safe since degree never decreases.

Use each region's own pad and take all maxima **before** combining
terminal indices. The following rules implement
[frontRow and backRow](../../src/Uniform2754ChainRimWarmMasks.lean).

* For v = 4 or 8 use the isolated limit h through five, then
  min(11,q,max(10,h)). Use key zero for the count on other masks.
* For q ≥ 13 pool the high front entries at fixed K by mask
  cardinality. Pool rear entries by `lastKey` in the high region or
  when s ≥ 4. The isolated indices needed then are 0 through 5, 10
  and 11. The unused indices 6 through 9 have distinct first key
  components. They cannot raise a used entry.
* In the coarse case take front maxima over all first masks at K
  and rear maxima over all attainable masks and count keys for q.
  These independent maxima bound each product termwise. Keep high
  and low families separate.

For a front remainder λ and an overlap r define

    L(λ,r) = ∑_{t=0}^λ x(λ+r,t+r) choose(t+r,r) 128^t X^κ(t),
    R(e,s) = ∑_{u=0}^e z(e,s,u) 128^u X^κ(u).

For each s ≤ a use 0 ≤ λ ≤ p and 0 ≤ r ≤ p−λ, with e = p−λ+s.
Use the high family for both factors exactly when λ+r > 12 or e > 12.
The replay separates the terms into low, high front with low rear
degree, and high rear degree. Set

    V(s,p) = ∑_{λ,r} (p−λ)↓r 2^(42(p−r)) L(λ,r) R(e,s),
    f(s,p)_t = ceil(p! [X^t] V(s,p) / 2^(93p+48s−64)).

Here ↓ denotes the falling factorial. A negative exponent shifts the
numerator left. The two
[features](../../src/Uniform2754ChainRimFeature.lean) give the binomial
and falling factorial. Subtract the overlap r from the front index
before replacing that index by its bucket. The resulting index
y = t+u satisfies y ≤ p+s. In the source packing a carry from index
above q would force the original degree above q−s. Such a term cannot
reach p ≤ q−K−b with s ≤ K−j.

The product has denominator 2^(42(p+r)+53s). Align r to p and
include p!/2048^p for all assignment picks. This gives denominator
2^(95p+53s). Storing f at shift 64+5s+2p leaves exponent 93p+48s−64.
Round each bucket once after the sum. In particular, the coefficient
at J is the entire tail before the ceiling.

## 5. Contract the price coordinates

The [five assignment blocks](../../src/Uniform2754ChainRimAges.lean)
supply the choices in §3. Their hits among age one survivors at eight
are i−t₈−l. In [kernel](../../src/Uniform2754ChainRimWarmKernel.lean)
the remaining slot count is q−c−p−s. The recent count after hits and
s is h−c+a−s+l. Substitution in
[sleepers](../../src/Uniform2754ChainRimWarmLift.lean) gives L−l low,
a−s+l medium and h−c hot slots. In particular, each count is
nonnegative, their sum is q−c−p−s, and

    y + (L−l) + (a−s+l) + (h−c) ≤ q−c.

This justifies the finite maximum in §4. With E the forward shift,
each slot acts by 1+wE/2048, for w equal to 1, 4 or 8. At argument
y+i the price bound supplies 128^y in the fee and a factor 128 for
each of i shifts. Thus one slot contributes (16+wX)/16. A shift
from coordinate J stays at J.

Write C = 16+X and M = 16+4X. On a column define
(Hτ)_i = 16τ_i + 8τ_{κ(i+1)}. For each fixed K,j,d,b and lane set

    U = ∑_l u_l C^(L−l) M^l,
    F = ∑_{s=0}^a a↓s 2^(a−s) M^(a−s) f(s,p),
    T = ∑_{c=0}^{min(6,h)} D(h,b,c,v) 16^c H^(h−c) τ(c,·).

Use the coarse convention in §3 where applicable. Otherwise sum
over each mask pair. Multiplication of U and F uses the saturated
rule. Take the ordinary dot product of its J+1 coefficients with T.
The identity for κ shows term by term that each choice of shifts
uses the correct upper price. All terms are nonnegative, so the
maximum with zero in `close` leaves the continuation unchanged.

The four stored shifts total 202+8b+5s+2p. The slot denominators
contribute 4(q−c−p−s) more bits. The extra factors 16^c and 2^(a−s)
align the terms at a common exponent

    E₀ = 202+8b+a+4q−2p.

Since b+a ≤ q, E₀ ≤ 202+12q ≤ 538. Define Z(q) to be the sum of

    2^(544−E₀) · dot(U F,T)

over all these lanes and indices. This proves the first inequality
of §1 under the stated input identifications.

For scalar arithmetic store coefficients below J and the total mass.
A product takes J(J+1)/2 products of ordinary coefficients and one
product of sums, hence 11 or 16 multiplications. Recover the tail
by subtracting the first J coefficients from the total. This exact
subtraction is nonnegative. Perform it before a dot product or a
ceiling. A Lean port can instead use (J+1)² explicit products.

## 6. Lean obligations and cost

The proposed split below keeps a mathematical sum with b explicit.
Use the same finite keys in a second function on naturals. For each
table prove that a lookup, divided by its grid, bounds the corresponding
rational coefficient. At each ceiling use the two inequalities
`x ≤ D · up(x,D)` and `D · up(x,D) < x+D` with D positive.
The first proves domination. The pair also checks an exact ceiling.

The following work is common to the grouped and saturated calculations.

1. Identify `Load.commonPrice` times `Load.unitCap` and 10^6 with the
   width weight. Compare the root digits and rank coefficients with
   [lanes and finalLane](../../src/Uniform2754ChainRimAction.lean).
   For a stored lane x at shift e and the corresponding source
   numerator v at shift 500, it suffices to show
   `2^e · v ≤ 2^500 · x`. Here v is the nonnegative output of
   `splitPrice` or `finalCost` with the true flag gate applied.
   For A take the sum of the two flags before maximizing. For D
   bound each output at shift 500 for every t₈, then sum the output
   bounds from six onward before rounding the pulse. An exact
   catalogue identity is another way to obtain these inequalities.
2. Prove the forward distribution invariant through `sweep` on sound
   states. A useful induction statement bounds the sum against every
   nonnegative continuation. Distribute by `planSum` and use `planOrder`
   for increases. Prove the rounded width pooling and state transitions
   of §2. Keep the 26 cutoff on both final scans.
3. Identify the menu guide, selection bytes, ticket factors and
   `sharedRaw.expand`. Relate
   [joint](../../src/Uniform2754ChainRimWarmLibrary.lean) and
   [menuCost](../../src/Uniform2754ChainRimWarmQuote.lean) to the
   overlap sum, including the carry bound, high test and mask maxima.
   Supply either the 159 price comparisons in §4 or the equality
   hypothesis of `priceEq`. Establish nonnegativity before distributing
   `close`.

The table estimates **additional handwritten Lean** if those facts
are available at the indicated boundaries. Each range covers the
definitions and proof of a separate statement. It excludes generated
data, the common source proofs and any performance work on the checker.
The estimates use the scale of the existing 278-line
[OffsetAction](../../src/Uniform2754ChainRimOffsetAction.lean) and
263-line [Feature](../../src/Uniform2754ChainRimFeature.lean) modules.
They are planning estimates, with no build or timing claim.

| Proposed statement | Proof boundary | Estimated lines |
|---|---|---:|
| `scanRows` | Expand `pooled` and `close`. Substitute the two minima for each ε. Split the age one picks and prove the sum G with b explicit. | 250 to 500 |
| `satPrice` | Prove κ addition, the price maximum, the three slot counts and the bound on the final argument. Induct on the list of slots. | 120 to 250 |
| `satFee` | Distribute κ over the overlap sum after the region and mask choices. Clear the variable shifts and prove the J+1 fee ceilings. | 150 to 300 |
| `satContract` | Use finite sum interchange and the forward hot action to obtain §5. Clear the common exponent and sum over lanes. | 200 to 400 |
| `satRowsOfChecks` | Connect the integer comparisons to `SatRows`, `satSum`, the direct sum and `retain_natural`. | 60 to 120 |

This gives about **780 to 1,570 lines** with explicit b and
an ordinary sum over the buckets. A port that cannot reuse the source
comparisons also needs the three common steps above. The estimates exclude the
optional proofs of the base B packing and the product of sums formula.
Neither the deletion lemma nor a joint three-destination choice is a
dependency.

For the finite checks split first by load and then by K. At each K
the proof can retain only the sum over j,d,b and the menus for K.
Use `10^6 · Z(q) ≤ satTicks[q−1] · 2^544` for each closed row.
Avoid a single reduction of all 26 rows. The number of generated
declarations, their storage and the kernel cost remain unmeasured.

The replay's `--counts` option gives the following totals over the
26 loads. A column with the class erased counts a distinct
(K,n,d,l) key. The final products include structural zeros.

| Object | Count |
|---|---:|
| States entering seven | 1,462,773 |
| Distinct (N,U,M,V,H) inputs to the older sum | 14,644 |
| Columns with the class erased | 236,871 |
| Columns including the two classes | 473,742 |
| Individual b digits through d, before the 25 cutoff | 2,688,850 |
| Stored fee polynomials at fixed s,p | 1,631,032 |
| Fine lane products | 5,271,840 |
| Coarse lane products | 215,328 |

The two scans cost more storage than the single grouped choice.
The final lane counts agree with [RetainGrouped](RetainGrouped2752.md).
This calculation avoids the degree-q extraction of
[RetainGrid](RetainGrid2752.md). It still needs the source comparisons,
the finite sums and all rounding proofs.

## 7. Reproduction

Run at the repository root with CPython 3.11 or later and assertions
enabled. No generated table files are needed.

```sh
S=docs/reduction/scripts
python3.11 -IB "$S/Uniform2754WorkerThreeRetainSatCheck2752.py"
python3.11 -IB "$S/Uniform2754WorkerThreeRetainSatCheck2752.py" --six
python3.11 -IB "$S/Uniform2754WorkerThreeRetainSat2752.py" --refine27 --counts
python3.11 -IB "$S/Uniform2754WorkerThreeRetainSatCheck2752.py" --row27
```

The [small checks](scripts/Uniform2754WorkerThreeRetainSatCheck2752.py)
use direct sums at loads 3, 5 and 7 over 1,960 synthetic states.
They compare both scans with the packed columns, including assignment
after step eight. They also check 2,471 hot shifts, 435 products,
2,225 fee coordinates by rational arithmetic and 628 ticket maps
against [MenuRows](scripts/Uniform2754WorkerThreeMenuRows.py).
The ticket cases cover load 7 and both regions at load 13. With
`--six` the fee tests cover 5,478 coordinates, including load 27,
and the other tests use the same cases with the extra coordinate.

For the 33 entries of §4, run the check script with `--prices`.
It prints c, i and π(c,i) through i = 4 and then each increase.
It compares the expanded values with all the load-specific maxima
computed from the moments. Use `--prices --six` to check the
extra column and print all 38 records for the tighter comparison.

The `--row27` check repeats the changed contraction with explicit
binomial expansions of the three slot types. It reconstructs the
lane weights one digit at a time and evaluates the shifts
at min(5,i+j) directly. It shares the books, two scans, menu
coefficients and moment inputs with the main replay. Compare its
output line to the one from `--refine27 --load 27`.

The full replay with `--refine27` prints q, the ceiling in millionths and the hexadecimal
numerator Z(q). Each row ends with a newline. The SHA-256 of those
26 lines is
`f8ef975cf891c646223401c0775edb815d891d5840ff2f9a8387a95b943e8dbd`.
The last two lines report the direct total, remaining room and digest.
Counts go to standard error. Use `--refine27 --load 27` for the one
changed row. A single load omits the combined digest and budget test.
Omitting `--refine27` reproduces the original five-coordinate rows.
