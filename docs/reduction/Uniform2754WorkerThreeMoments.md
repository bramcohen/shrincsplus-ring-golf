# Terminal moments from the signed recurrence

**Status.** Paper, unrefereed. Reproduced by exact integer
calculation. This supplies the terminal function used in the
load-six menu and the same function through load 28. It does
not supply menu bounds or a Lean certificate.

## 1. What the calculation returns

Use the definitions in the `ee113a28` source tree.
Let N(c,h) be [RimArithmetic.numerator](../../src/Uniform2754RimArithmeticDef.lean)
and let D=(1020 · 32400²)⁷⁹. We compute N for 0≤c<6 and
0≤h≤d−c, with d=6 or d=28. The terminal price at (c,i) is

    1[i=0]                                  for c≥6,
    max(0, Δ^i N(c,·)(0)) / D               for c<6 and c+i≤d,
    (Δr)(h) = r(h+1) − 256 r(h).

This follows directly from [rateTable](../../src/Uniform2754OrdinaryHistoryProbeOwnerFlat.lean)
19 and 45, [positiveParts](../../src/Uniform2754OrdinaryHistoryProbeOrderedPositive.lean)
38, [inverse](../../src/Uniform2754OrdinaryHistoryProbeOrderedNewton.lean)
19–20 and 35 and [mix](../../src/Uniform2754OrdinaryHistoryProbeSignedMix.lean)
20–22. The initial function is N(c,h)/(D · 256^h). Applying
the pair (−256,256) maps r(h)/(D · 256^h) to
(Δr)(h)/(D · 256^h). Repeat i times and take h=0.
Take the positive part **only at the end**. At iteration i
we need just entries 0 through i of the starting row.

The [table bridge](../../src/Uniform2754ChainRimBridge.lean)
45–53 states a sufficient equality for using a stored table.
Here the input comes from evaluating the numerator itself. No
entry of a stored table enters the calculation. Matching a
particular generated Lean table would require comparing its
entries or proving that equality separately.

## 2. Guards

Start with the 122 triples of [Guard](../../src/Uniform2754RimArithmeticGuard.lean)
15–137, of total weight 255. The
[guard code](scripts/Uniform2754WorkerThreeMomentsGuard.py)
reads that list and checks the file digest. At a fixed target
g and helper q, `hits` (149–156) depends on the ranks through
four booleans. Group helpers by these booleans, adding weights.
For each target direction pair, sum the four helper direction
pairs by their four-bit hit mask, separately for each position
type. The six types are the center and the five contributions
of `positions` (142–147), in order.

Summing over submasks of the complement of m gives `avoid` for
a single type. Indeed the hit mask must be disjoint from m.
After processing each bit the subset sum includes both choices
for it when available. Thus after four bits every admissible
mask occurs once. The empty exclusion totals 4 · 255 = 1020
per type. For cut (l,r) always take the first exterior type and
add the others when l=0, r=0, l<2 and r<2 respectively. Only
the reaches clipped at 2 affect these choices.

Call the center and exterior counts a and b. Accumulate the
target weight times (−1)^popcount(m) by the pair (a,b). The
complement has the same parity since there are four bits.
Multiply each signed coefficient by a^c b^h to get its sieve
contribution. For c+h≤1 use the exceptions in `guards`
(171–180), with `singleCenter` = 2320. Multiply the result by
1020^(78−c−h). This gives T_v(c,h) for the nine clipped cuts.

## 3. Slots and ranks

The [main script](scripts/Uniform2754WorkerThreeMoments.py)
evaluates [DefSlot](../../src/Uniform2754RimArithmeticDefSlot.lean)
7–39. Each leaf has a positive empty branch and a negative used
branch. At a join take every ordered pair and multiply the signs
and multiplicities. At a slot add the results for both turns,
swapping the input and output cuts on the second turn. Subtraction
of one in these branches and cuts is natural subtraction.
For a fixed starting cut u, iterate the four heights and retain
the integer coefficient M_u(p,v,d′) for each pattern, output
cut and total cost. Identical states have identical continuations.
Consequently adding coefficients and dropping zeros preserves
the signed sum, including at the intermediate heights.

To compute the [rank polynomial](scripts/Uniform2754WorkerThreeMomentsRank.py)
enumerate the four-letter words on 0…7 with sum 12 in lexicographic
order. Their 315 weights from [DefRank](../../src/Uniform2754RimArithmeticDefRank.lean)
6–14 sum to 2025. The script compares the resulting histogram with
the last alphabet in [EarlyWords](scripts/Uniform2754WorkerThreeEarlyWords.py).
For a target t write L(S) for the helper weight clearing t strictly
on every position in S. The superset sums in `losses` compute all
16 values. Let S be the selected positions of p, numbered from 0.

    E_i = Σ_{j≥i, j∉S} 2^(3−j) L(S ∩ [i,j)).

This expands `exits` because a departure at j requires exactly
the preceding selected positions to clear and contributes all
directions after j. Hence a=E_0 and b=L(S). Each available side j
adds 8 L(S ∩ {j}) + 16200 · 1[j∉S] to x. Each available target j
adds 16200 + 2^j E_(j+1) to x and 2^j L(S ∩ [j+1,4)) to y.
These are lines 35–50 of DefRank.

Use K_p(c,f,i) for the coefficient of z^i in the target-weighted
sum of (a+bz)^c (x+yz)^f. All coefficients are nonnegative.
The script checks max(a+b,x+y)<2^19 for each term. At z=1 the
weighted sum is therefore below 2^(11+19d) for c+f≤d, since
2025<2^11. Substituting z=2^(11+19d) and extracting digits is
exact. The missing factor 32400^(78−c−f) from `kernel` is
included below.

## 4. Contraction

For each starting cut u and pattern p first form the signed sums

    R_v(k) = Σ_{d′} M_u(p,v,d′) (A−d′)^k,
    B(i,n) = Σ_v Σ_{j=0}^n binom(n,j) R_v(n−j) T_v(i,j).

The output of this block at (u,c,h) is

    32400^(78−c−h) Σ_p Σ_{f=0}^h binom(h,f) 32400^(h−f)
        · Σ_{i=0}^{c+f} K_p(c,f,i) B(i,h−f).

Here R and B are local to the summand p. Expand both finite sums
and combine the two powers of 32400. This gives
[`contract` and `block`](../../src/Uniform2754RimArithmeticDef.lean)
10–19 term by term. Since i+j≤c+f+h−f=c+h, restricting each
intermediate triangle to total degree d is exact. Keep all center
indices through d in the inner block, even though only c<6 is
needed at the end.

Start by expanding the heights 9,8,7,6 from cut (0,0) to identify
the 14 cuts with nonzero rows. For each of these use the guard
table and heights 5,4,3,2 with A=56. These slots end at reaches
at most 2. Use their output as T for the heights 9,8,7,6 with
A=256−77=179. The value at cut (0,0) is N.

## 5. Reproduction

From this directory, with assertions enabled, run

```sh
python3 -IB scripts/Uniform2754WorkerThreeMoments.py
python3 -IB scripts/Uniform2754WorkerThreeMoments.py --degree 28
```

The first command suffices for load six. Each digest covers
ASCII rows `c h value` in increasing (c,h) order, separated
by single spaces and terminated by LF, including the last row.
The two values hashed are N(c,h) and max(0,Δ^h N(c,·)(0)).
The 12 entries with c≤2 and c+h≤4 in the first array also agree
with [the earlier Warm data](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/data/Uniform2754WarmMoments.txt).

```text
degree 6 entries 27 positive 25
numerators adfc5954b5647341e31ccbebd82130e466be326540eb8f8f16f3b4fdcf922fab
positive parts efecf28ce09d31aa006c23b3ec9e3716d3f75b1811e01b81fa87ea528ee59b1b
degree 28 entries 159 positive 108
numerators 6b170d5164175f331b9fc41038517103742a2fb0ead1af811a825d69c8bcf286
positive parts 671e4e17b019fc6ec81b3d97e949d9d8fb350e58b25542924e6d98ad10c90dae
```
