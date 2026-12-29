# Five terminal coordinates for joint retain at 2,752

The 26 direct ceilings sum to **1023.764720 µG**. With the natural
terminal allowance of 105.096406426 µG, the subtotal is 1128.861126426 µG.
This leaves 7.138873574 µG under F = 1136 before the single fee of
123/1000 µG. The [integer replay](scripts/Uniform2754WorkerThreeRetainSat2752.py)
computes the ceilings from source. The comparison with the Lean functions
is a conditional paper bound. The source proofs and the kernel timings
remain open.

The key choice is to divide the terminal price at index i by 128^i.
Take a maximum over indices at least four. All later shifts and products
then use five coordinates. The two offset scans keep both original
minima. This avoids moving an old bonus across a selection.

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
These ceilings replace the old dyadic targets for
[row Z](LeanRemaining2752.md). They do not prove the old targets.

```lean
def satTicks : List ℕ :=
  [0, 0, 3, 103, 1497, 12227, 67343,
   275945, 895808, 2366613, 5361625, 10753856, 18928033, 30928771,
   43906540, 55992862, 65939025, 76506657, 82290358, 87329921, 88678414,
   86964978, 75824646, 70809676, 66968764, 49756330, 60444248, 42760477]

def satCap (t : Fin 28) : ℚ := (satTicks.getD t.val 0 : ℚ) / 10^6

def SatRows : Prop := ∀ t : Fin 28, 3 ≤ t.val + 1 → zRow t ≤ satCap t

theorem satSum : (∑ t, satCap t) = 1023764720 / 10^6 := by
  decide +kernel
```

For `directOfRows`, replace `JointRows`, `zCap` and `zSum` together.
The first two loads vanish by [accountRate](../../src/Uniform2754ChainRimOffsetAction.lean).
The other 26 bounds give `directPrice (2^500) jointTable ≤ 1023764720 / 10^6`.
Keep `terminalOfRows` with its three small comparisons. Given `WalkRows`,
[retain_natural](../../src/Uniform2752LocalFourM1.lean) now applies since

    1000 · 1023764720 + 105096406426 = 1128861126426 ≤ 1136 · 10^9.

The resulting bound on the sum of `retainedAt` is 1136 + 123/1000.
The row checks leave `WalkRows` as a separate input.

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
mask v, output c and age two count t₈, use
[MenuRank](scripts/Uniform2754WorkerThreeMenuRank.py) at shift 500.
Sum the charges with output at least six into c = 6 at this t₈.
Then round up at shift 32+8b and take the maximum over t₈ to get
D(h,b,c,v). The pulse identity
[kernelSix](../../src/Uniform2754ChainRimWarmKernel.lean) permits
this order. The c = 6 column is zero for h < 6. Both maxima bound
each possible choice with a nonnegative continuation.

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

Write κ(i) = min(i,4). The identity κ(i+j) = κ(κ(i)+κ(j)) gives
the multiplication rule X^5 = X^4 for five nonnegative coefficients.
Use the [positive differences](Uniform2754WorkerThreeMoments.md)
through degree 28. For each c ≤ min(6,q) and t = 0,…,4 define

    τ(c,t) = max_{0≤i≤q−c, κ(i)=t} ceil(2^74 price(c,i) / 128^i).

An empty maximum is zero. At c = 6 use the pulse with value one at
zero and zero elsewhere. For every valid i we have

    price(c,i) ≤ 128^i τ(c,κ(i)) / 2^74.

### A short source check for the price

For c < 6 the 159 comparisons need only 33 table entries. In the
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

For a direct proof against the installed [price](../../src/Uniform2754ChainRimBridge.lean),
check the following on 0 ≤ c < 6 and 0 ≤ i ≤ 28−c.

    2^74 · ChainRim.nums c i ≤ denominator 0 · 128^i · π(c,i).

Here [denominator 0](../../src/Uniform2754RimArithmeticDef.lean) is
(1020 · 32400²)^79. The pulse follows by definition. These inequalities
and the three increasing updates suffice for the upper bound. They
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
at four is the entire tail before the ceiling.

## 5. Contract the five coordinates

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
from coordinate four stays at four.

Write C = 16+X and M = 16+4X. On a column define
(Hτ)_i = 16τ_i + 8τ_{κ(i+1)}. For each fixed K,j,d,b and lane set

    U = ∑_l u_l C^(L−l) M^l,
    F = ∑_{s=0}^a a↓s 2^(a−s) M^(a−s) f(s,p),
    T = ∑_{c=0}^{min(6,h)} D(h,b,c,v) 16^c H^(h−c) τ(c,·).

Use the coarse convention in §3 where applicable. Otherwise sum
over each mask pair. Multiplication of U and F uses the saturated
rule. Take the ordinary dot product of its five coefficients with T.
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

For scalar arithmetic store coefficients zero through three and
the sum of all five. A product costs 1+2+3+4 ordinary coefficient
products and one product of sums. Recover the tail by subtracting
the first four from the sum. This subtraction is exact and
nonnegative. Perform it before a dot product or a ceiling. For a
Lean port five explicit buckets with 25 products also suffice.

## 6. Lean obligations and cost

The proposed split below keeps a mathematical sum with b explicit.
Use the same finite keys in a second function on naturals. For each
table prove that a lookup, divided by its grid, bounds the corresponding
rational coefficient. At each ceiling use the two inequalities
`x ≤ D · up(x,D)` and `D · up(x,D) < x+D` with D positive.
The first proves domination. The pair also checks an exact ceiling.

The following work is common to the grouped and five-coordinate routes.

1. Identify `Load.commonPrice` times `Load.unitCap` and 10^6 with the
   width weight. Compare the root digits and rank coefficients with
   [lanes and finalLane](../../src/Uniform2754ChainRimAction.lean).
   For a stored lane x at shift e and the corresponding source
   numerator v at shift 500, it suffices to show
   `2^e · v ≤ 2^500 · x`. Here v is the nonnegative output of
   `splitPrice` or `finalCost` with the true flag gate applied.
   For A take the sum of the two flags. For D sum the pulse at a
   fixed t₈ first. Prove the tests for each feasible input before
   taking a maximum. An exact catalogue identity is another way to
   obtain these inequalities.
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
| `satFee` | Distribute κ over the overlap sum after the region and mask choices. Clear the variable shifts and prove the five fee ceilings. | 150 to 300 |
| `satContract` | Use finite sum interchange and the forward hot action to obtain §5. Clear the common exponent and sum over lanes. | 200 to 400 |
| `satRowsOfChecks` | Connect the integer comparisons to `SatRows`, `satSum`, the direct sum and `retain_natural`. | 60 to 120 |

This gives about **780 to 1,570 lines** with explicit b and five
ordinary buckets. A port that cannot reuse the source comparisons
also needs the three common steps above. The estimates exclude the
optional proofs of the base B packing and the eleven-product formula.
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
The five-coordinate calculation avoids the degree-q extraction of
[RetainGrid](RetainGrid2752.md). It still needs the source comparisons,
the finite sums and all rounding proofs.

## 7. Reproduction

Run at the repository root with CPython 3.11 or later and assertions
enabled. No generated table files are needed.

```sh
S=docs/reduction/scripts
python3.11 -IB "$S/Uniform2754WorkerThreeRetainSatCheck2752.py"
python3.11 -IB "$S/Uniform2754WorkerThreeRetainSat2752.py" --counts
```

The [small checks](scripts/Uniform2754WorkerThreeRetainSatCheck2752.py)
use direct sums at loads 3, 5 and 7 over 1,960 synthetic states.
They compare both scans with the packed columns, including assignment
after step eight. They also check 2,471 hot shifts, 435 products,
2,225 fee coordinates by rational arithmetic and 628 ticket maps
against [MenuRows](scripts/Uniform2754WorkerThreeMenuRows.py).
The ticket cases cover load 7 and both regions at load 13.

For the 33 entries of §4, run the check script with `--prices`.
It prints c, i and π(c,i) through i = 4 and then each increase.
It compares the expanded values with all the load-specific maxima
computed from the moments.

The full replay prints q, the ceiling in millionths and the hexadecimal
numerator Z(q). Each row ends with a newline. The SHA-256 of those
26 lines is
`f0a9de4747458bcdf8501ce8c293aa0898f7f449c1b0cd77729a6c3d0bd48295`.
The last two lines report the totals and digest. Counts go to standard
error. Use `--load 28` to run one load with the same input checks.
A single load omits the combined digest and budget test.
