# A uniform bound for the six prefix steps

**Paper proof, unrefereed.** For the [four cubes of `grid`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceReady.lean#L34-L38),
every threshold function `H` and every `t : Fin 28`, both
[`Check grid H t`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftReplayTotal.lean#L41-L45) and
[`ready grid H t`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftLightTop.lean#L55-L57) hold. The numerical inputs
are 29 seed inequalities (1) and 116 packet inequalities (2), one
of the latter per cube and input count `k`. Neither calculation evaluates
a walk. The same inputs cover all three widths and all six steps.

With `validated`, [`flightUpper`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftLightTop.lean#L97-L103) and
[`entire`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean#L146-L162) this gives, on paper,

```text
measured t ≤ ∑ p ∈ range 8, subtotal grid H t p.
```

For loads 20 through 28 the [left side equals `joined t`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754LightLargeTickets.lean#L20-L23).
For loads 6 through 19 use the [named settings](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean#L67-L108)
to price `joined` itself. The reduction for those settings is already
proved. The numerical price of the right side is a separate obligation in
both ranges. See [Last walk §1](Uniform2754WorkerThreeLastWalk.md#1-from-measured-to-eight-subtotals).

## 1. Two finite inequalities

Put `P = 2^500`, `D = 2^192`. Write `C(n,r)` for a binomial coefficient,
zero for `r > n`. For the [seed words](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceLight.lean#L5-L67),
`digits l true = 0x0` at every `l` from 0 to 28. Thus `F = 1`
carries no mass. Keep both flag indices in the sum to match the
input to `start` and check

```text
16 ∑_{k=0}^l ∑_{F=0}^1 digit l k F ≤ 15 P                  (0 ≤ l ≤ 28).  (1)
```

For one cube `A` at a time set

```text
B(k,n,t) = Packet.bound (A (k+n) n t) (k+n)
B(k,n)   = ∑_{t=0}^n B(k,n,t)
R(k,n)   = C(28-k,n) 4^n B(k,n) / P.
```

The [bound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTracePacketCore.lean#L9-L16) adds the two arms over all surviving
counts, omitting the padded slot of arm one. Use the actual rounded
integers in the cube. For each of the four cubes check

```text
∑_{n=0}^{min(25,28-k)} C(28-k,n) 4^n B(k,n) ≤ P           (0 ≤ k ≤ 28).  (2)
```

All terms are nonnegative. In particular every `B(k,n,t)/P ≤ 1` in
range. Summing over `t` here also covers a different maximizing `t`
at each surviving count later on. The following maxima are rounded up
in units of `10^-9`. For (1) the reported ratio is the arm sum divided
by `P`, before multiplying by 16.

| Input | Index of maximum | Upper bound in these units |
| --- | ---: | ---: |
| Seed | 28 | 931624110 |
| [16, first](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceCube16B1.lean#L30-L36) | 28 | 931715369 |
| [32, first](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceCube32B1.lean#L30-L36) | 23 | 944015595 |
| [64, first](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceCube64B1.lean#L30-L36) | 21 | 960257509 |
| [16, middle](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceCube16B7.lean#L30-L36) | 20 | 977411655 |

For a kernel check one can split (2) by cube and by `k`. Reduce the
sums on the existing cube literals. No rational division, maximum,
new rank computation or prefix data is needed in the check.

## 2. The quantity to propagate

Fix a width `u ∈ {16,32,64}`, a load `q ≤ 28` and arbitrary natural
thresholds. Use [`binding`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceLightBridge.lean#L37-L46) with
[`curve`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceChainRecord.lean#L33-L37). Thus step zero takes the first
cube of its width and the next five take the middle cube. Write
`W = S.state j` and `d = S.old j` for the
[two parts of the input](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceLight.lean#L149-L182) at step `j`.

Use the effective summation range of `gross (eligible W)` for a
live index `(k,i,g,c,F,G,C)`. The count indices satisfy `k+i+g+c ≤ q`.
The loops in `gross` take `F` from 0 through 1 even at `i = 0`, and `G,C` from
0 through `min(g,1), min(c,1)` respectively. The filter `eligible`
sets the summand to zero for `i < F`. Thus the effective range of
`F` is 0 through `min(i,1)`. The
[row index](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceShadowDomain.lean#L6-L16) `(k,i,g,F,G)` drops `c,C`
and uses `k+i+g ≤ q`. Define

```text
L_j(k) = gross (eligible W) q k
M_j    = ∑_{k=0}^q (L_j(k) + d k).
```

By [`gross` and `eligible`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceLight.lean#L88-L96), `L_j(k)` sums
the live indices with this first coordinate. Count each old value just
once. We claim

```text
M_j ≤ 15D/16 + (j+1) 2^80 < D                              (0 ≤ j ≤ 6).  (3)
```

Only `0 ≤ j ≤ 5` is needed for either conclusion. `Check` tests
`List.range 6`, and `ready` takes `j : Fin 6`. The bound at `j = 6`
is the output of the last induction step.

The sums in this argument use ordinary nonnegative rational arithmetic
after casting. [`comb`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceWildMath.lean#L7-L16) and
[`chooseN`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceLight.lean#L116-L121) have the same recursion, which
[`chooseEq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceFallback.lean#L49-L53) identifies with binomial
coefficients.

### 2.1. The seed

At [`start`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceFlow.lean#L50-L56) only `g=c=G=C=0` can contribute.
For `l=k+i` set `w_l = C(q,l)(u-1)^(q-l)`. A retained live entry
is the ceiling of

```text
D w_l digit(l,k,F) / (u^q P).
```

For fixed `k,l,F` with `k ≤ l`, the unrounded term goes to
[`erased`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceLight.lean#L102-L106) exactly when the flag is ineligible
or the live entry is zero. In either case it is absent from the live
sum. The digit at `l=0` is zero. The
[initial old value](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceLight.lean#L178-L179) applies one ceiling to the
combined discarded terms for each `k`. Even charging a full unit for
every possible live and old rounding gives

```text
M_0 ≤ (15D/16) ∑_l w_l/u^q + 2·29² + 29 ≤ 15D/16 + 2^80,
```

by (1) and the binomial theorem.

## 3. From an input to all its fee rows

Assume (3) at step `j < 6`. Let `A = S.stage j` and let `(a,b)` be
[`age u j`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceLight.lean#L158-L165). Direct substitution gives
`1 ≤ a ≤ 2016` and `b ≤ 2a` throughout.

### 3.1. The age guard

For a fixed row index put `p=q-k-i-g`. In
[`foldAge`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceAgeIntake.lean#L14-L25) write `X` for the evaluation
point. This gives the polynomial

```text
U(X) = ∑_{c=0}^p ∑_{C=0}^{min(c,1)}
       W(k,i,g,c,F,G,C) a^c (1+4X)^C (1+2X)^(c-C) (a+bX)^(p-c).
```

All weights in it are distinct terms of `M_j`. Hence
`U(1) ≤ M_j (5a)^p ≤ D (5·2016)^28 < 2^1024`. This includes the rows
with `k>9`. Every coefficient is nonnegative and at most this evaluation, so
substitution at base `2^1024` has no carries. Equivalently use
[`part_age`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceShadowAgeDigits.lean#L82-L95) and the
[binomial expansion](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceShadowAgeDigits.lean#L19-L28). Thus
the [sample at m](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceFlow.lean#L22-L31) is the ceiling of
`[X^m] U(X) / a^p`. This uses only the age guard.

### 3.2. The fee guard before rounding

For an output row `(l,i,g,F,G)` with `l ≤ 9` let `T` be its
[`dot`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceIntake.lean#L11-L23) with `bounds A`, divided by `P`.
First replace each sample by its value before the ceiling, obtaining
`T₀`. We will use the sum over **all** such valid output rows.

```text
∑ T₀ ≤ ∑_{k=0}^q L_j(k) ∑_{0 ≤ n ≤ q-k, k+n ≤ 9} R(k,n).                 (4)
```

To see this, expand `feed` with `0 ≤ t ≤ n ≤ l` and
`0 ≤ h ≤ min(t,1)`. The term vanishes if `G+h > 1`. Otherwise it
uses the input row

```text
k = l-n,   g₀ = g+t,   G₀ = G+h,   m = n-t
```

with the same `i,F`. This row is valid since `k+i+g₀ ≤ l+i+g` and
`G₀ ≤ g₀`. Its sample multiplier is

```text
C(G₀,h) 4^h C(g₀-G₀,t-h) 2^(t-h).
```

Now fix a single live input `(k,i,g₀,c,F,G₀,C)` and fixed `n,t`.
Each contributing `h` determines at most one output row by the
displayed equations. Sum over `h`, extending to the full coefficient
of degree `t` in the first two factors below. The age contribution
after removing `a^p` is the coefficient of degree `n-t` in the
remaining factors. Their product is at most the coefficient of
degree `n` in

```text
(1+4X)^G₀ (1+2X)^(g₀-G₀)
    · (1+4X)^C (1+2X)^(c-C) (1+(b/a)X)^(q-k-i-g₀-c).
```

This polynomial is coefficientwise bounded by `(1+4X)^(28-k)`.
There are `q-k-i` factors and each slope is at most four. The
contribution, apart from the input weight, is therefore bounded by
`C(28-k,n) 4^n B(k,n,t)/P`. Summing over `t` and then the other
indices gives (4).

### 3.3. Rounding the samples

There are at most `4·29³ < 2^17` output rows. Each uses fewer than
`2^7` triples `(n,t,h)`, since `2(1+…+10) = 110`. A nonzero
multiplier is at most `4^h 56^(t-h) ≤ 56^9 < 2^54`. Here
`G₀ ≤ 1` and `C(g₀-G₀,t-h) ≤ 28^(t-h)`. By (2) the remaining factor
`B(k,n,t)/P` is at most one. Charging one unit for each **use** of a
rounded sample gives

```text
∑ T ≤ ∑ T₀ + 2^78 ≤ M_j + 2^78.
```

Every individual row is nonnegative, so its unscaled dot plus `P`
is at most `(D + 2^78 + 1) P < 2^1024`. This proves
[`Flow.enough`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceFlow.lean#L33-L37) for each required row and,
with §3.1, [both guards](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceLight.lean#L72-L80). Up to here the proof
has never unpacked a fee.

## 4. Closing the induction

### 4.1. Live and rejected slots

For each of the same rows,
[`dot_bound`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceShadowFee.lean#L62-L67) identifies the numerator
of `T` with the sum of raw fees over `2(l+1)` slots. Now apply
[`fee_slot_of_enough`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceShadowFee.lean#L96-L101) and
[`fee_upper`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceShadowFlow.lean#L101-L106). Each
[slot read](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceAgeIntake.lean#L11-L12) costs at most its raw fee
divided by `P` plus one.

In detail, row `(l,i,g,F,G)`, slot `r` in arm `f`, gives the
index `(r,l-r,i,g,f,F,G)` for `0 ≤ r ≤ l`. The two physical
positions are `r` and `l+1+r`. The inverse recovers the row by
adding the first two counts and shifting the two older counts and
flags back. Thus each slot is charged at most once.
[`clip` and `reject`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceLight.lean#L85-L100) keep the value in
the new live sum or add it to the new old sum when the live value
is zero. The ineligible case `r=l,f=1` occurs only in the rejection
sum and is [zero padding](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceShadowLoss.lean#L30-L44). Both functions
drop `l>9`. The total of the live and rejection sums is therefore
at most the right side of (4) plus `2^78 + 2^22`, since
`20·2^17 < 2^22`.

### 4.2. Old entries and spill

The [other two terms](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceLight.lean#L120-L146) use `share` and
`top`. For fixed input `k` put `m=q-k` and `r=min(m,2)`.
At `h+y=n`, summing `share m h y` gives

```text
[X^n] (1+4X)^r (1+2X)^(m-r) ≤ C(28-k,n) 4^n.
```

For each allowed output `s ≤ k+n`, `top A k n s` takes the
maximum over `0 ≤ t ≤ n` of the sum of its two arms, with the
same omission of padding. Replace each maximum by the sum over
`t`, then sum over `s`. The result is at most `B(k,n)`.

Consequently the two terms before the final ceilings, summed over
the output counts, cost at most

```text
projection    ∑_k d(k)   ∑_{0 ≤ n ≤ min(25,q-k)}           R(k,n)
spill         ∑_k L_j(k) ∑_{0 ≤ n ≤ min(25,q-k), k+n > 9} R(k,n).
```

For `q ≤ 9` the spill sum is empty. In general its indices and
those of (4) are disjoint. This is why the live input pays only
one application of (2). The projection acts only on old entries.
The final two ceilings add at most `2·29`. Adding §4.1 and applying
(2) separately to the two parts of the input gives

```text
M_{j+1} ≤ M_j + 2^78 + 2^22 + 2·29 ≤ M_j + 2^80.
```

This proves (3), since `15D/16 + 7·2^80 < D`. The induction proves
`S.test j = true` for all six steps, giving `Check`.

### 4.3. Storage

[`jointSource`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftLightGross.lean#L66-L72) adds the same `d(k)`
at every live index with first coordinate `k`. We need a pointwise
bound at this stage. For each such index the sum of its live value
and `d(k)` is at most `L_j(k)+d(k) ≤ M_j < D`. In Lean this is
exactly the hypothesis of `grossEnough`, since
[`columnMass` and `legalMass`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftLightGross.lean#L53-L55)
are `gross` and `eligible`. Apply
[`columnStored`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftLightStore.lean#L104-L113) to get
[`HasLight`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftLightSaved.lean#L55-L58) at each `j : Fin 6`,
hence `ready`. Summing the repeated copies of `d(k)` over all
indices would give a different quantity from (3).

## 5. Reproduction

Run from `docs/reduction` in the source checkout.

```sh
python3 -IB scripts/Uniform2754WorkerThreeWalkGuard.py
```

The [script](scripts/Uniform2754WorkerThreeWalkGuard.py) reads the seed
words with the digest check in
[SixInputs](scripts/Uniform2754WorkerThreeSixInputs.py). It matches
the [nested `put` definitions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceTable.lean#L13-L19) for the four
cubes and all 4·29 = 116 source sheets, including every row
expression. A sheet fixes a cube and `l = k+n`. Inequality (2)
fixes a cube and the input count `k`, then sums over entrant
counts `n` using a different sheet for each `n`. The two counts
of 116 therefore refer to different index sets. The first
two widths at block one use constant rows at `t=0`. Their two
entrant polynomials agree because the starting positions are
three and two, and the short start is the maximum of the start
and two. The script checks this equality on every book row.

For (2) only mask zero is read. In
[`estimate`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceQuote.lean#L21-L46) its slots precede all higher
masks, at offsets `2j, 2j+1` for `0 ≤ j ≤ k+n`. With
[the books](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceBooks.lean#L8-L15) and the
[starting positions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceGenerate.lean#L92-L110) as in
[Six §2](Uniform2754WorkerThreeSix.md#2-rank-coefficients-without-a-stored-table), [SixRank](scripts/Uniform2754WorkerThreeSixRank.py)
groups equal triples of linear polynomials by frequency.
[The six coefficient fields](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceGenerate.lean#L45-L67) give the
two coefficients of each polynomial. At mask zero
[orientation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceCore.lean#L35-L42) gives the sign `(-1)^popcount`.
Thus for each of the two books the needed signed coefficients are
those of the sum of

```text
sign · frequency · center^k · long^(n-t) · short^t.
```

A sum over the 16 masks in one book has absolute coefficient sum
at most `16·1445·(256·1445)^28`, using the individual linear
polynomial bounds checked in
[SixPrefix](scripts/Uniform2754WorkerThreeSixPrefix.py). Even twice
this fits in a 560-bit field. This justifies taking the positive
and negative parts from separate packed sums, including the
cross-book additions. The replay uses the signed expansion of
[High walk §2](Uniform2754WorkerThreeHighWalk.md#2-integer-fields-and-the-prefix) for all degrees together.
It also compares against the direct packed expansion through
degree four.

For coefficients `v,w` of the two signed sums take the positive
parts of `v` and `w-v`, with denominators `den` and `2·den`.
The last second-arm entry is zero. Apply
[`encode`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceQuote.lean#L9-L13) followed by
[`amount`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainWarmProofTraceCore.lean#L21-L23). Equivalently round up after
scaling by `P`, then round up to a multiple of
`2^max(0,bitLength-25)` using the bit length of that first
integer. The carry case in `encode` increases the shift and
halves the mantissa, preserving this result. The coefficient
bound above gives a shift below 1024 even after scaling and
carrying, so the 35-bit codes fit. The script sums the decoded
slots, checks (1) and (2) with integers and checks the rounding
and packing margins in §§2–4.
