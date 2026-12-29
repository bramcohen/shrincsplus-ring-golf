# Grouped retain with two width-specific steps and an empty rear lane

The grouped bound for the direct price is **1016.573717 µG** after
rounding each load upward to millionths. At F = 1136 this leaves
**119.426283 µG** for the natural terminal price, before the one fee
of 123/1000 µG. The [integer replay](scripts/Uniform2754WorkerThreeGroupedPair2752.py)
and [unpacked check](scripts/Uniform2754WorkerThreeGroupedPairCheck2752.py)
evaluate the proposed bound. Its connection to the installed Lean
functions is conditional on the source comparisons in §5.

There are two changes to [RetainGrid](RetainGrid2752.md).

* Keep the three widths separate until the free positions at step two
  have been priced. Their denominators cancel against the root.
* At K ≥ 5 or h ≥ 6, keep the empty rear mask separate. Its fee uses
  one front coefficient. The nonempty masks share one rear maximum.

The cutoffs, [three-way choice](RetainGrouped2752.md#one-choice-three-destinations),
fine lanes and 512-bit digit all stay the same. In particular this
calculation uses the grouped bound on the two offset scans. It needs
no saturation of the terminal price or special case at load 27.

## 1. Replacement goals

Use `zRow` and `jointTable` from [RetainJointPort](RetainJointPort2752.md)
at book unit 2^500. Write q = t.val + 1 and let N(q) be the integer
in §4. Under the input identifications below the two comparisons are

    zRow t ≤ N(q) / 2^512 ≤ pairCap t      (3 ≤ q ≤ 28).

Use the following proposed terms in the same `Joint2752` namespace.

```lean
def pairTicks : List ℕ :=
  [0, 0, 3, 109, 1578, 12903, 71114,
   291440, 946153, 2498303, 5658299, 11349173, 19927491, 32503332,
   46030442, 58519961, 68676181, 79398964, 84768161, 89528251, 89596323,
   87257178, 75469872, 67723844, 62141866, 47309931, 50051291, 36841554]

def pairCap (t : Fin 28) : ℚ := (pairTicks.getD t.val 0 : ℚ) / 10^6

def PairRows : Prop := ∀ t : Fin 28, 3 ≤ t.val + 1 → zRow t ≤ pairCap t

theorem pairSum : (∑ t, pairCap t) = 1016573717 / 10^6 := by
  decide +kernel
```

Replace `JointRows`, `zCap` and `zSum` together in `directOfRows`.
The first two loads vanish by
[accountRate](../../src/Uniform2754ChainRimOffsetAction.lean).
The other 26 give `directPrice (2^500) jointTable ≤ 1016573717 / 10^6`.
The original dyadic targets are separate. A sufficient terminal input
is `dutyPrice (naturalDeck gridUnit) ≤ 117578906 / 10^6` from the
[Warm](Uniform2754WorkerThreeWarm.md) budget. Then 1016.573717 +
117.578906 = 1134.152623 ≤ 1136. Use the actual terminal comparison
in the joint sum. The old terminal ticks need replacement
to account for the [refined admission rule](../../src/Uniform2754ChainRadiusProofPalette.lean).

### Exact change to the rational grouped row

Define `groupedPairRow` by these two substitutions in the rational
`groupedRow` of [RetainGrouped](RetainGrouped2752.md). Keep the source
book and menu ceilings. The extra dyadic grids of §§2–4 belong only
to the evaluator. The intended intermediate statement is

    zRow t ≤ groupedPairRow t ≤ N(t.val + 1) / 2^512.

**Input to step three.** Let W₁(u) be the output of the root and step
one for width u, including its weight. Let S₂(R) apply the second book
with free rate R and unchanged marked rates. Make the substitution

    S₂(16/15) (∑_u W₁(u))    ↦    ∑_u S₂(u/(u−1)) (W₁(u)).

Equivalently, at state (k,i,g,0,f,m,0) use the coefficient

    choose(F,e) ∑_u W₁(u)(k,i,g,0,f,m,0) (u/(u−1))^e

at each e. The marked choice and second book are common. This
identity follows by distributing over u. To adapt a proof by
nonnegative continuations, unfold one more step at the actual width
and start the shared-rate comparison at three. The common suffix
through six, old-bonus argument and map from W to G are unchanged.

**Coarse summand.** Keep the same condition K ≥ 5 or h ≥ 6. Fix
K,j,d,b,l,c,s,y. Use U = ∑_M U(M,d,l), D₀ = D(h,b,c,0) and
D₊ = ∑_{v≠0} D(h,b,c,v). In each degree region keep the front
maximum. In the rear maximum restrict the mask to v ≠ 0, keeping
all allowed count keys. Let F₊(s,p,y) be the rational fee obtained
from these two maxima by the original overlap. For F₀ use the same
front maximum and the unit rear. In the unscaled notation of §3,

    F₀(s,p,y) = if s = 0 then p! x(p,y) / 2^(53p) else 0.

Here x is the front integer, so 42p comes from its scale and 11p
from the assignment picks. Inside the rational sum replace

    U (D₀ + D₊) F_all(s,p,y)    ↦    U (D₀ F₀(s,p,y) + D₊ F₊(s,p,y)).

Keep choose(d,b), a↓s, the price and the three shift operators on
the outside. In the proof split the original sum over v before the
rear supremum. Bound each v ≠ 0 by its own membership in the
restricted supremum, and rewrite the zero term by the unit identity.
Then distribute the common factors. This proves domination directly
from the source rows. The old inequality with F_all on the right
alone would be insufficient. The fine case is identical.

## 2. Pool after the free selections at step two

Use the positive expansion of [RetainDelta](RetainDelta2752.md#forward-expansion)
and the [integer ranks](Uniform2754WorkerThreeRetainSat2752.md#2-positive-inputs-through-step-six).
An integer at shift a stands for its value divided by 2^a. Take each
positive part after the signed difference. Keep the two flag charges
separate and round each up at shift 32+8n for n activations. Align it
to shift 232 by multiplying by 2^(8(25−n)). All activation counts
are at most 25.

Fix a width u in {16,32,64}, lit count ℓ > 0 and n₁ activations at
one. The root and the first lane give a state (k,i,g,0,f,m,0)
with k+i+g = ℓ+n₁. Thus F = q−k−i−g = q−ℓ−n₁ free positions
remain. The age-three count is zero. At both steps the free rate
is [current](../../src/Uniform2754ChainRimAction.lean) = u/(u−1).
For e free selections at two the exact root and free factors are

    choose(q,ℓ) choose(q−ℓ,n₁) (u−1)^F u^n₁ / u^q
        · choose(F,e) u^e / (u−1)^e
      = choose(q,ℓ) choose(q−ℓ,n₁) choose(F,e)
        · u^(n₁+e) (u−1)^(F−e) / u^q.

The exponent F−e is nonnegative, including at the boundary e=F.
For an integer implementation let H be the least common multiple of
the three denominators of [weight](scripts/Uniform2754WorkerThreeSixInputs.py)
at q, including the factor 10^6. At fixed u first sum by (k,i,g,f,m)
the products of

    H weight(u,q) (64/u)^q choose(q,ℓ) choose(q−ℓ,n₁) u^n₁,

the root integer at shift 500 and the aligned first lane. Multiply
by choose(F,e) u^e (u−1)^(F−e) and sum over u at fixed state and e.
This postpones a factor which depends only on u,F,e. It is exact
before the next lane because the books at step two agree.

For t selections in age two including r marks, use
choose(m,r) choose(g−m,t−r) 4^r 2^(t−r). Keep n = e+t ≤ 25.
With K = k+n use the aligned lane at (K,n,t,j,flag). Accumulate
at (j,K−j,i,g−t,flag,f,m−r). Divide each destination sum upward by

    H · 64^q · 2^500 · 2^432.

Indeed the two lanes contribute 464 denominator bits and the
destination uses shift 32. There is no intermediate state ceiling
at step one. For steps three through six use the four free rates
31/30, 481/480, 1, 1 and the unchanged shift-32 transitions of
[RetainGrid](RetainGrid2752.md#producing-the-operands). Each rate
dominates its width-specific value. Every later use is monotone
in the state weights.

## 3. Keep the empty rear outside the maximum

Use the [deletion argument](RetainGrouped2752.md#moving-an-old-bonus)
and the grouped columns G(K,n,d,l). For clarity, write W for the
distribution entering seven. At fixed k,i,f form

    T = ∑ W(k,i,g,c,f,m,h) (1+4z)^(m+h)
          (1+2z)^(g+c−m−h) (1+z)^(q−k−i−g−c),

summing over g,c,m,h. For r old selections and l surviving positions
of age one add

    choose(r,n) [z^r]T [z^(i−l)] (1+4z)^f (1+2z)^(i−f)

to G(k+n,n,r−n+i−l,l). This uses n ≤ min(r,25). Of the d selected
positions left after seven, send b ≤ min(d,25) to eight and pay for
p = d−b assignments. Their multiplicity choose(d,b) stays outside
the fee.

Fix the first output j ≤ K. Write a = K−j, h = j+b, L = q−K−d.
Use A(K,n,j,M) from
[RetainGrouped](RetainGrouped2752.md#one-choice-three-destinations).
For D(h,b,c,v) take the peak **at each last output C**. If
V₈(v,j,b,t,C) is the numerator of
[finalLane](../../src/Uniform2754ChainRimAction.lean) at shift 500,
store the following integer at shift 32+8b

    d(v,c) = ceil(∑_{0≤C≤h, min(C,6)=c} max_{0≤t≤b} V₈(v,j,b,t,C)
                  / 2^(468−8b)).

For C ≥ 6, [saturated](../../src/Uniform2754ChainRimWarmKernel.lean)
reduces the price mix to the same pulse at every C. All the other
menu factors are independent of C. Thus one may add the peaks and
round once. This holds for the maximum of the responses over
each rear class as well.
This order also bounds the maximum of the sums in RetainGrouped.
It requires no common maximizing t.

At K < 5 and h < 6 keep all 15 first masks M and 16 last masks v.
In the remaining region take the maximum of the front coefficients
over M at K. Split the rear choices as follows.

1. For v = 0 the rear product is the unit. No rear push is made.
   The [shared key](../../src/Uniform2754ChainRimWarmMasks.lean)
   for the empty mask has cardinality zero and no isolated key
   shares it. Thus pooling leaves just z(0,0,0) = 1.
2. For v ≠ 0 take the maximum of the rear coefficients over **nonempty**
   masks and all their attainable count keys at q. For isolated 4 and 8
   include h through five, then min(11,q,max(10,h)). This set contains
   every contributing entry of every used shared key. The unused
   counts 6 through 9 for q ≥ 13 have different first key components.

Take each maximum separately in the two regions of the degree test.
All coefficients are nonnegative. For fixed v ≠ 0 the nonempty
maximum bounds its raw entry and each entry pooled with it. For
v = 0 use the unit exactly. Thus we can price the two disjoint sums
separately. In particular, the coefficient at (0,0,0) in the nonempty
maximum is zero for every region checked by the unpacked calculation.

Here is the integer form of the fee. Write x(n,i) and z(e,s,u)
for the front and rear ticket integers, with
[denominators](../../src/Uniform2754ChainRimTickets.lean)
2^(42n) and 2^(42e+11s). Use the original draw, repetition and
pad rules. Keep the fine pooling in
[RetainDelta](RetainDelta2752.md#menu-and-difference) or the two
coarse choices above. For each s ≤ a and y ≤ p+s put

    V(s,p,y) = ∑ 2^(42(p−r)) (p−λ)↓r choose(t+r,r)
                   x(λ+r,t+r) z(p−λ+s,s,u),
    f(s,p,y) = ceil(p! V(s,p,y) / 2^(93p+48s−64−8y)).

Use 0 ≤ λ ≤ p, 0 ≤ r ≤ p−λ, 0 ≤ t ≤ λ, 0 ≤ u ≤ p−λ+s
and t+u = y. The symbol ↓ denotes the falling factorial. Use high
for both factors exactly when λ+r > 12 or p−λ+s > 12. The
[feature product](../../src/Uniform2754ChainRimFeature.lean)
pays p!/2048^p. After alignment over r the denominator is
2^(95p+53s). The fee grid is 64+5s+2p+8y. A negative exponent in a
divisor moves the power of two to the numerator.

For the empty rear the sole possible terms have s = u = 0 and
λ = p, hence r = 0. This gives the entire empty fee in one line,

    f₀(p,y) = ceil(p! x(p,y) / 2^(51p−64−8y)).

The front uses high precisely at p > 12. Call the ordinary formula
with the nonempty maximum f₊. There is no rounding of a difference
between two fees.

## 4. Integer contraction

Use the four checks in [RetainGrid](RetainGrid2752.md#producing-the-operands).
For the left operand use U(M,d,l) = ∑_n A(K,n,j,M) G(K,n,d,l).
In the coarse region sum over M before rounding U. Align the lanes
as in §2 and divide upward by 2^232. Check the following bounds
on the stored integers.

| Operand | Shift | Strict upper bound |
|---|---:|---:|
| uₗ, left weight | 32 | 2^111 |
| d(v,c), last lane for one mask | 32+8b | 2^33 |
| t(c,i), terminal price | 74−8i | 2^75 |
| f, any fee including f₀ and f₊ | 64+5s+2p+8y | 2^94 |

Write C = 8+X, B = 8+4X, H = 8+8X. For the applicable masks use

    U*  = ∑_l uₗ C^(L−l) B^l,
    Dᵥ* = ∑_c d(v,c) 8^c H^(h−c) ∑_i t(c,i) X^(q−i),
    F*  = ∑_s a↓s 4^(a−s) B^(a−s) ∑_y f(s,p,y) X^y.

Here 0 ≤ l ≤ L, 0 ≤ c ≤ min(h,6) and 0 ≤ i ≤ q−c. At c = 6 the
only price is the unit at i = 0. In the fine region take the sum
of U* Dᵥ* F* over M and v with their own fees. In the coarse region
use the single expression

    U* (D₀* 4^a B^a ∑_y f₀(p,y) X^y + (∑_{v=1}^{15} Dᵥ*) F₊*).

Write z for coefficient q of the chosen expression. For this
(K,j,d,b) add to N(q)

    choose(d,b) z 2^(512−E),     E = 202+8b+2a+3q−p.

The [degree-q identity](RetainGrid2752.md#integer-polynomials)
applies to each summand since L+h+a = q−p. The empty case uses
s = 0. In particular E ≤ 202+11q ≤ 510 and E ≥ 0.

For packing use X = 2^512. At X = 1 the bounds for U*, the sum of
Dᵥ* and each F* are respectively 2^116 · 16^L, 2^120 · 16^h and
2^101 · 64^a, all strict. The last uses the ratio (a−s)/48 ≤ 28/48
between successive scale factors. Bound the two coarse fees by
the same number and add the two **disjoint** D sums. There is no
factor two. Including up to 15 first masks still costs fewer than
2^509 in coefficient sum by [the digit estimate](RetainGrid2752.md#digit-bound).
The same individual bounds apply before any product, including
when a later factor vanishes. Hence truncating after degree q is
safe and the digit read is exact. Apply choose(d,b) after extraction.

## 5. Proof obligations and size

1. Identify the weights, root digits, two signed ranks and last
   catalogue with [lanes and finalLane](../../src/Uniform2754ChainRimAction.lean).
   The [common comparisons](Uniform2754WorkerThreeRetainSat2752.md#6-lean-obligations-and-cost)
   on charges apply unchanged. Prove a two-step expansion of
   [sweep](../../src/Uniform2754ChainRimOffsetAction.lean) against
   any nonnegative continuation. Use F = q−ℓ−n₁ to cancel the
   denominator in §2. Sum by state and e before applying the common
   lane. The ceiling is at each output of step two. Apply the usual
   one-step domination four times.
2. Prove the old-bonus deletion inequality, then the grouped
   multiplicity in §3. These are the additional combinatorial
   lemmas required by the grouped route. Keep the 26 cutoff on both
   scans and the factor 2048^(−p) on the assignments. Check the
   mask maxima before applying any ceiling to U.

   For a coarse bound defined by a maximum of whole responses,
   bound each admissible response in its own rear class first.
   The coefficient maxima in §3 give such bounds by positivity.
   Divide the response by 2048^p for comparison with the fee,
   which already includes that divisor. The factor a↓s and the
   price mix are outside the fee. In the fine case distribute
   the sum over v without taking a maximum.
3. Identify the selection bytes, pad and ticket recurrences,
   [sharedRaw](../../src/Uniform2754ChainRimWarmMasks.lean) and
   [joint](../../src/Uniform2754ChainRimWarmLibrary.lean). Split
   the finite rear sum at v = 0. For the empty case rewrite the
   rear ticket to the unit and use e = p−λ+s = 0. For the other
   case an entrywise bound by the nonempty maximum suffices.
4. For the [installed price](../../src/Uniform2754ChainRimBridge.lean)
   it suffices to check 159 inequalities for 0 ≤ c < 6 and
   0 ≤ i ≤ 28−c,

       2^74 · ChainRim.nums c i ≤ denominator 0 · 256^i · t(c,i).

   Here [denominator 0](../../src/Uniform2754RimArithmeticDef.lean)
   is (1020 · 32400²)^79. The replay derives t from the positive
   [moment differences](Uniform2754WorkerThreeMoments.md). Use
   the unsaturated array, including its zero entries. The pulse
   follows by definition.
5. Check every grid inequality, the four size tests and the digit
   bound. At each load finish with

       10^6 · N(q) ≤ pairTicks[q−1] · 2^512.

   These tests on proposed outputs acquire proof value only after
   checking the recurrences and their source bounds.

Across the 26 loads the replay stores 1,462,773 states entering
seven and 236,871 grouped columns. There are 1,631,030 ordinary fee
rows and 4,485 extra empty rows indexed by (q,K,p). The 5,271,840
fine terms are unchanged. Each of the 215,328 coarse tuples uses
one extra product with the empty fee before the common left
multiplication. These counts include structural zeros in the
final loops. There is no kernel resource measurement here.

## 6. Reproduction

From the repository root with Python 3.11 or later run

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeGroupedPair2752.py --counts
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeGroupedPairCheck2752.py
```

Both commands accept `--load 27` for one row. Each prints q, the
integer ceiling and hexadecimal N(q). For all loads the SHA-256
of the 26 ASCII lines including their final line feeds is

    010f49ab0e7b8bac5861187c2ce22435c42a65eee5cf771eea9c847f71e82ae3

For the last book alone run the second command with `--last`.
It verifies that t = 0 attains the maximum in all 134,160 output
rows, with 1,372,800 comparisons against t > 0. It also checks
each rounded entry against the t = 0 sum. For these inputs the
two orders of summation and maximization therefore agree.

The second calculation keeps (u−1)^F in the first state and
divides by (u−1)^e when applying the second lane at each width.
It checks all 793,715 step-two output entries against the pooled
calculation. It prices the empty fee again through the ordinary
overlap. Finally it expands the three shift polynomials by binomial
coefficients and sums the price indices directly. Both calculations
share the input books, later transitions, grouped columns and
ordinary fee generator. Equality of the replay outputs checks the
integer calculation. The comparisons to the installed functions in
§5 remain open.
