# Item 14 · fourteen ordinary cells at width 16

> **Walk update.** The numerical input F below uses superseded Walk rows.
> Reprice F before using the combined bound.
> See [Refined Walk bills](Uniform2754WorkerThreeWalkBill2752.md).

**Conditional paper proof, unrefereed.** At K=5713 the long, short
and weak estimates in [Trial](Uniform2754WorkerThreeTrial.md) can use
just the **width 16, load 11–24** part of the ordinary grid, both
columns. The remaining 70 cells use existing Lean results. With a
tighter repair bill and the 92 tail the range becomes 12–24. There
are also options that require only the excess column.

Two facts make this possible. The early marks use a raw first moment.
For the trial we clip each place at the threshold of the excess itself.
This removes the excess from the mean used to price distinct pairs.

## 1. Sufficient inputs and conclusion

Use G=2¹²⁷, U=10⁶, c=`Alt131.c`, C=cG=128/131+2⁻⁵²,
s=5713/4002=197/138, b=s·78/100, θ=C/b and H(v)=(s v−C)₊.
Thus 0<θ<1. Use the same `point2752`, `actualGrid` and `actualHeavy`
throughout. All prices below are in μG. Write

    R* = U s · tableCost repairRate,
    B* = U s · (actualHeavy.pooledCost + 2/10^16),
    L* = U   · actualGrid.sumFee (fun p => p.value H),
    M* = U s · actualGrid.sumFee Load.linearFee.

Fix tier k, width w=16·2ᵏ, load n=1,…,28 and i=n−1. Let u be
`Load.unitCap k`, p be `Load.commonPrice k i`, and X be
`ordinaryMass k a` for uniform a in `Bucket n`. For a selected set J
of cells, the two inputs E and M₀ are upper bounds for

    Σⱼ∈J U p · Eₐ H(u X),       Σⱼ∈J U p · Eₐ [s u X].                 (1)

Here H(u X)=s u·(X−C/(s u))₊. Thus per-cell comparisons to the
[ordinary table](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/generators/CandidateOrdinaryTables.py) as in
[Trial §2](Uniform2754WorkerThreeTrial.md#2-which-physical-comparisons-suffice)
suffice. An aggregate proof of (1) also works. A dash omits the
corresponding input. Loads are inclusive. No case selects width 64.

| Case | Width 16 | Width 32 | E | M₀ | Repair | R* ≤ | Tail | B* ≤ |
|---|---|---|---:|---:|---|---:|---:|---:|
| 14 | 11–24 | — | 7673 | 22924 | Rw | 9712 | 168 | 1090 |
| 13 | 12–24 | — | 7491 | 21998 | Rp | 9623 | 92 | 982 |
| 18E | 9–26 | — | 7956 | — | Rw | 9712 | 168 | 1150 |
| 16E | 10–25 | — | 7860 | — | Rp | 9623 | 168 | 1090 |
| 16W | 11–24 | 18–19 | 7904 | — | Rw | 9712 | 168 | 1150 |
| 24A | 9–24 | 14–21 | 8578 | — | Rw | 9712 | 168 | 1150 |

Here Rw uses the wider allowances for both retained and late
terms. **Cases 13 and 16E in this table assume the paid terminal
and the late projection are available together** (Rp). A smaller
bound on the same bill also suffices. Section 3 gives the sources.
Section 5.1 gives alternate ceilings without the paid terminal.

For **any one** row of this table, every
[pinned](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPWitnessPinned.lean#L55-L57)
[window](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPWindow.lean#L43-L71) with q≥380688
satisfies `p ≤ allowanceAt q`, where p here is its payment. For
Q≥3 and q=Q−2 this gives `actual ≤ ENNReal.ofReal ((Q/G : ℚ) : ℝ)`
under the same [witness fields](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPWitnessFromRow.lean#L76-L89)
as Trial §§5–6, with d=6 and the stated 2²⁵ specialization of the
weak payment. The original 2²⁶ version works too.

The grid comparisons on J, the common physical receipt and the
payment, law and bridge premises remain inputs. The arithmetic
checker tests the prices of the proposed comparisons only.

## 2. Two bounds from the existing plan

For each cell take the two integers (a,d) in
[`literal k i`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29CostLiteral.lean#L9-L98). Write

    W = U p s u,     A = W a/(2¹⁹² wⁿ),     D = W d/(2¹⁹² wⁿ).

These are the two `literalPrice` entries with weight U p s. The dyadic
factor is [`dyad`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29Point.lean#L7) with
[scale 2¹⁹²](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29IntegerBase.lean#L8). For x≥0 let

    F_b(x) = x−y + y²/(4b),     y=min(x,2b).

This is [`Moment.fee`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/MomentPrice.lean#L11-L12) at b.
We claim, separately for every cell,

    U p · Eₐ [s u X] ≤ A,       U p · Eₐ F_b(s u X) ≤ D.                (2)

Use the [physical block](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29ContactsGridBase.lean#L48-L61)
at load n. Its extra at each column is precisely the additional
charge of the presented bucket. Subtract this extra in
[`physicalAmount`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29ContactsGridBuild.lean#L11-L20) and
[`allRegular`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29ContactsGridBase.lean#L16-L40).
What remains is `pre.amount 0`=u X pointwise. Averaging over the
guard columns and then `Build` gives the uniform bucket average by
`guardMean` and [`integrated`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29ContactsGridBuild.lean#L21-L38).

* For the first bound, the [per-cell linear identity](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29ContactsGridLinear.lean#L19-L32)
  gives the mean of the sum of extra and u X. Use
  [`firstCellRate`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29ContactsFirstAll.lean#L34-L52)
  with [`selectedPlan`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29Settled.lean#L8-L16).
  Cancel `repairRate k i`. This bounds Eₐ[u X] by `quoteFirst`.
* For the second, apply [`Prefix.averaged`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29Local.lean#L51-L69)
  with the **zero** extra. The right side becomes the block's
  [`direct`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29Conditional.lean#L25-L32).
  Apply [`integratedDirect`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29ContactsGridDirect.lean#L17-L39)
  to `selectedPlan.nz`, `.step` and `.last` at k,i, with n≤28.
  Its right side is [`quoteOwners`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29ContactsBill.lean#L41-L54).
  Finally F_b(s u X)=s F_{0.78}(u X) since both arguments of the
  minimum scale by s.

In both arguments use the individual comparison **inside**
[`checkedMean` and `checkedDirect`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29LiteralBridge.lean#L7-L25).
In detail, apply `initialBill` to
[`fullTable k i`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29FullBundle.lean#L12-L31) at 0 and 16,
respectively. Rewrite by `values.1` or `values.2`, divide by wⁿ
and multiply by the nonnegative u. This proves each comparison
before summing. Multiplication by U p s gives (2).

To price the excess observe, for x≥0,

    (x−C)₊ ≤ x,
    (x−C)₊ ≤ (1−θ)x + θ F_b(x),
    (x−C)₊ ≤ F_b(x)/θ.                                                (3)

Indeed F_b(x)≥0 and F_b(x)−(x−b)=(2b−y)²/(4b). This proves the
second inequality since θb=C. For the third, on C≤x≤2b,

    F_b(x)−θ(x−C) = (x−2C)²/(4b).

Beyond 2b this difference is affine with slope 1−θ≥0. Below C use
nonnegativity. Thus a bound on the ordinary excess contribution
of any one cell is

    T = min(A, (1−θ)A+θD, D/θ).

Each entry in the minimum bounds the same expectation. In particular
there is no division of the repair bill by θ. Case 24A uses just A.

## 3. Combining the cells

At additional charge z≥0 one has H(z+u X)≤s z+H(u X). The mean
is additive. By [`tableSplit` and `tableLinear`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29ContactsBill.lean#L10-L63)
and the two integrations of §2,

    L* ≤ R* + E + Σⱼ∉J Tⱼ,
    M* ≤ R* + M₀ + Σⱼ∉J Aⱼ,      or     M* ≤ R* + Σⱼ Aⱼ.

Replace T by A for 24A. In all cells together Σ A≤40546.437404787
and Σ D≤18938.427072547 by direct rational summation. As a cross-check
the [two-sided Lean bounds](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29CostTight.lean#L6-L11) give
40546.437402971 < Σ A < 40546.437417247. The literal upper estimate
alone therefore cannot establish a scaled mean ≤40000. Its lower
bound concerns the literal sum only.

The next table rounds up the prices of the selected numerical
entries to a billionth of a μG. The two columns on the right
bound the complementary sums to whole μG. In the last four rows
the mean uses **all** old entries.

| Case | Selected excess | Selected mean | Other excess | Old mean used |
|---|---:|---:|---:|---:|
| 14 | 7672.264261938 | 22923.617067100 | 3804 | 7572 |
| 13 | 7490.462317991 | 21997.494602723 | 4195 | 8705 |
| 18E | 7955.805027287 | — | 3143 | 40547 |
| 16E | 7859.723053819 | — | 3372 | 40547 |
| 16W | 7903.258770793 | — | 3163 | 40547 |
| 24A | 8577.332342576 | — | 2497 | 40547 |

For R* and B* use [`lowSplit` and `coreSplit`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29Balance.lean#L14-L23)
and the [combined receipt](Uniform2754WorkerThreeReceiptSum.md#1-one-receipt).
In that receipt write F for the retained term before adding
0.123 and use Eₗ for its late term, separate from (1). Set
f=5713/4379. In μG the bound for R* is

    f·2786.815191 + s·(F + 0.123 + 2132570680/2²⁰ + Eₗ + 9.199).

| Repair | F | Eₗ | Result rounded up |
|---|---:|---:|---:|
| Rw | 1069.202906 | 1144 | 9711.805207765 |
| Rp | 1064.010591209 | 1139739434/2²⁰ | 9622.938094936 |
| Ra | 1069.202906 | 1139739434/2²⁰ | 9630.350312428 |

Rp uses [the paid terminal alternative](Uniform2754WorkerThreeFourReceipt.md#terminal-part-and-conclusion)
with `paidJoinedThree`, `paidJoinedFourOnce` and `paidJoinedFive`.
Its 105.096406426 and the direct price 958.914184783 give F.
The [combining theorem](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752ChainWarmFour.lean#L99-L107)
is conditional. Supply the repaired `Current` and the 26
direct witnesses as in Four receipt, with the three paid bounds
for loads 3–5 and the [paper terminal rows](Uniform2754WorkerThreeLastWalk.md#3-adding-the-prices)
for 6–28. In particular this is not a closed Lean estimate.

Rp and Ra both need [the late projection](Uniform2754WorkerThreeLateProjection.md)
with the same guide as the retained estimate. In units of
2⁻²⁰ μG the three terms are

    665816948 + 89133172 + 384789314 = 1139739434.

The middle term here uses 447 prices from the integer plans.
The plan argument was checked against the definitions and the
arithmetic was reproduced by a second reader. This remains an
external argument using the
[shared projection rule](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainLateProofDpSharedTotal.lean#L22-L43).
The [generated tariff modules](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/data/README.md#L30-L61)
for the older allowance use a different price sum, 89609654.
The repository supplies their generator and manifest. They
verify the older price allocation only when their plan
premises and Lean proofs are checked. The tighter 89133172
remains a paper estimate.

Rw alone cannot be substituted for Rp at unchanged ceilings. For instance, even
using 7859.723053819 for the selected 16E excess, Rw plus that
amount plus 3372 exceeds 20855.
For the high price use [`within109`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754PairedHighIntegrated.lean#L33-L37)
under its slice hypothesis, the cut deep bill and either
[the 168 tail](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPPinnedBounds.lean#L55-L62)
or [the 92 tail](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPPinnedBounds92.lean#L30-L36).
These give B*≤1089.996210041 and B*≤981.503456418 respectively.
The charge 2/10¹⁶ is inside the scale. More explicitly
[the high calculation](Uniform2754WorkerThreeReceiptSum.md#2-scaled-highs)
gives

    B* ≤ f·109 + s·(520025277/2²⁰ + tail + 2/10¹⁰).

In 18E, 16W, 24A and Raw the displayed 1150 simply relaxes
1089.996210041 from the 168 tail. Case 13 alone in the main
table uses 92. Either the indicated calculation or a direct
proof of the stated B* ceiling suffices.

Here are convenient ceilings L,M,B for L*,M*,B*. For example, in
case 14, 9712+7673+3804=21189 and 9712+22924+7572=40208. The last
column will pay for distinct pairs.

| Case | L | M | B | P |
|---|---:|---:|---:|---:|
| 14 | 21190 | 40210 | 1090 | 186 |
| 13 | 21310 | 40330 | 982 | 186 |
| 18E | 20812 | 50259 | 1150 | 444 |
| 16E | 20855 | 50170 | 1090 | 440 |
| 16W | 20780 | 50259 | 1150 | 445 |
| 24A | 20787 | 50259 | 1150 | 445 |
| Raw | 18903 | 40000 s | 1150 | 747 |

In case 13 the separate upward roundings give L*≤9623+7491+4195
=21309 and M*≤9623+21998+8705=40326. We allow one more unit
in L and four more in M. Then M−L=19020 as in case 14 and
the pair bound P=186 from §4 applies unchanged.

For a check near the L ceilings, round only the complementary
ordinary sum to a whole unit and round the two other terms upward
to nine decimals. The two smallest differences on the grid are

    16E   20855 − 9622.938094936 − 7859.723053819 − 3372 = 0.338851245,
    24A   20787 − 9711.805207765 − 8577.332342576 − 2497 = 0.862449659.

If all three terms are rounded up to whole units there is
equality in these cases. Non-strict inequalities suffice.

Raw is a separate corollary. Keep the excess and high hypotheses
of Trial (1) and require only the raw mean M*/s≤40000. For example
use Rw and the 168 tail with the full excess comparison of
[Trial §2](Uniform2754WorkerThreeTrial.md#2-which-physical-comparisons-suffice).
By the [full grid sum](Uniform2754WorkerThreeReceiptSum.md#window-test-with-the-excess-column),

    L* ≤ 9190.958993358 + 9711.805207765 = 18902.764201123 ≤ 18903.
In particular [`tableFirst`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29ContactsFirstAll.lean#L49-L52)
and [`ordinaryMean`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29Settled.lean#L8-L16) give this raw
mean as soon as U·`tableCost repairRate`≤11596, since
11596+28403.08814≤40000.

## 4. Clip and subtract on the same tape

Fix the window, its tape law μ and rate r. For each place j put

    Xⱼ=s xⱼ,      hⱼ=(Xⱼ−C)₊,      dⱼ=min(c,Xⱼ/G),
    e=U Eμ Σhⱼ,   m=U Eμ ΣXⱼ.

By [`tail_bound`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPTail.lean#L32-L70) with
L*≤L, and the raw marginal and rescaling steps of
[`meanOK3_D`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754FinalPMeanOK3.lean#L37-L67) with
M*≤M,

    0 ≤ e ≤ r L,       0 ≤ m ≤ r M,       UG Eμ Σdⱼ = m−e.              (4)

The identity follows from G dⱼ=Xⱼ−hⱼ. Keeping this subtraction is
useful even though we have **only an upper bound** for e.

We also have, with ordered pairs,

    Eμ Σⱼ≠ₗ dⱼ dₗ ≤ (1+1/U)(Eμ Σdⱼ)².                                 (5)

Here is the change of test needed for (5). Use
[`replay_iff`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754DrawPReplay.lean#L13-L22)
with old carry zero and take g(v)=min(c,s v/G). It vanishes at zero
and is nonnegative for v≥0. Given a key k and the vector N of
counts in the mask roll, let Tⱼ be zero at disallowed places and
`grid.test g (tier j) (N j)` elsewhere. Then

    Eμ dⱼ = E_{k,N}[Tⱼ],     Eμ[dⱼ dₗ] = E_{k,N}[Tⱼ Tₗ]   (j≠l).

The first is [`TableLaw.marginal`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29Trajectories.lean#L43-L58).
The existing [`binary`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29Trajectories.lean#L60-L74)
specializes to a different clip, so repeat its proof. Test the full
replay on v ↦ g(vⱼ)g(vₗ). For fixed k use `conditioned`. In each
roll term, `FitsCert.two` factors the average on the uniform bucket
body at the two distinct coordinates. At each coordinate apply
`atOne` to g using the two properties above. This gives Tⱼ Tₗ
inside the **same** roll. This argument uses the entire vector
replay, which two separate marginals would not supply.

Now use [`Reweighted.tape`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29Distinct.lean#L95-L106)
with v=d and f=`grid.test g`. The test condition follows from
[`Grid.good`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29Grid.lean#L13-L30). For the other inputs
take the masks' limits, census, law and exact rates as in
[the original application](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754FinalPMeanOK3.lean#L69-L73).
This proves (5) with no independence assumption on μ.

Apply [`meanok_pointwise`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754FinalPMeanOK.lean#L59-L85)
with V=d, so the required domination is equality. Its difference of
squares is exactly the ordered sum in (5). Take expectations,
subtract c and multiply by UG. By (4) and (5),

    UG (Eμ max(c,ΣXⱼ/G)−c) ≤ e + κ(m−e)² ≤ e + κ(r M−e)²,
    κ = (1+1/U)/(2 C U).

On 0≤e≤r L≤r M this last expression increases with e. In fact the
increment from e to e′≥e is

    (e′−e) · (1−κ(2 r M−e−e′)) ≥ 0,

since 2κ r M<1 even at r=3.114 and M=40000 s. Substitution of r L
therefore gives **r L + r² P**, where P=⌈κ(M−L)²⌉. No lower
estimate on the actual excess has been used.

## 5. Paying the same windows

As in [Trial §4](Uniform2754WorkerThreeTrial.md#4-paying-the-trial-and-the-nine-windows)
the live header costs at most 1, and the large scores cost at most
r² B since r≥1. Apply the window's `point` to get

    UG (Eμ trial.tape.mx−c) ≤ r L + 1 + r²(P+B).                        (6)

For the Raw row this also gives Trial (2), because 18903 r + 1
≤18910 r and 747+1150≤1970. For every other case use (6) directly.

Write d=`Dpt w` and m₀=max(C−b, r·40000/U)=r/25. The amount
U·[`availableOff`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPWindowOffset.lean#L55-L56)
at the [36/100 choice](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPFundedOffPoint36.lean#L37-L54)
is

    20000 r + 1150 r² + (m₀² + U(m₀−C+d)²)/(4d)
      + (36/100)(b/d−1)r·19573 + UG·Cap.F w.                            (7)

This uses the [shift](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/MomentMean.lean#L14) and
[`availG`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPFundedOffPointG.lean#L46-L49).
The values of UG·`Cap.F w` are 100 through L, then 118, 194 and
346 as in Trial §7. Here are lower bounds on (7) minus the right
side of (6), rounded down after subtraction.

| Case | G | H | I | J | K | L | M | N | O |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 14 | 35 | 39 | 41 | 163 | 68 | 6618 | 7493 | 8795 | 10705 |
| 13 | 23 | 28 | 32 | 160 | 83 | 6674 | 7651 | 9139 | 11378 |
| 18E | 95 | 96 | 92 | 196 | 55 | 6490 | 7077 | 7841 | 8798 |
| 16E | 116 | 118 | 116 | 225 | 98 | 6564 | 7223 | 8113 | 9285 |
| 16W | 126 | 128 | 124 | 230 | 93 | 6535 | 7134 | 7913 | 8888 |
| 24A | 119 | 121 | 116 | 222 | 84 | 6525 | 7120 | 7896 | 8866 |
| Raw | 1701 | 1717 | 1743 | 1920 | 1935 | 8636 | 9598 | 10689 | 11804 |

In each window the right side of (6) need only be at most (7).
The smallest displayed margins in the seven rows above are
35 (G), 23 (G), 55 (K), 98 (K), 93 (K), 84 (K) and 1701 (G),
respectively. Thus the 35 bound for case 14 drops to 23 in
case 13.

These comparisons supply the **expectation** premise of
[`funded2754Off`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPFundedOffset.lean#L86-L105).
The [nine `RowOkG` checks](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPFundedOffPointG.lean#L59-L99)
supply a different premise, `ValidAtOff`, via
[`valid_of_rowOkG`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPFundedOffPointG.lean#L135-L144)
and `validAtOff_point2752_36`. Both are needed. The 40000 and
19573 in (7) are parameters of that fixed amount. In particular we
have not bounded M by the former or L by the latter. Pass the
trial, entry, low, edge, early and pay as in the
[final inference](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPWindowBoundOffsetATrue.lean#L37-L45)
and use `ceilingIff`. This proves the claimed window bound.

### 5.1 Alternatives without the paid terminal

Ra replaces the paid terminal calculation with the two
**unproved price targets** of the
[batched warm allowance](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainPhysicalInvoiceBatched.lean#L8-L15)
and the [terminal allowance](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainPhysicalInvoiceBudget.lean#L22-L45),

    F ≤ 951.624 + 117.578906 = 1069.202906.

On that route the warm proof still needs the repaired `Current`.
Ra also retains the conditional late projection of §3. Rw uses
the same two retained targets with the wider late allowance.
A proof of the **combined** F ceiling suffices in either row
since [`Prices.low`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainPhysicalInvoiceBudget.lean#L31-L42)
uses their sum with the 0.123 fee. No separate warm bound of
951.624 follows from the 958.914184783 direct estimate.

In particular the late input to **both Ra and Rp** is conditional.
Use [`pooled_split`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainLateProofDpPooled.lean#L15-L24)
and the following three bounds in ticks.

| Component | Ceiling | Evidence required here |
|---|---:|---|
| Direct | 665,816,948 | [Paper calculation](Uniform2754WorkerThreeLate.md), unrefereed. The [generated scalar checks](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/data/README.md#L250-L270) reproduce the older 723,609,753 total. [`weightedDirect`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainLateProofDpDirectBound.lean#L37-L47) still requires the small-load and recurrence bounds. |
| Projected | 89,133,172 | [Integer plans](Uniform2754WorkerThreeLateProjection.md#checking-the-exported-inequalities), checked against the definitions and replayed over 50 groups and 447 prices. [Lean certification](Uniform2754WorkerThreeLateProjection.md#what-remains-for-lean) still requires the suffix chains, tariffs, sum and excluded dependencies. |
| Incomplete | 384,789,314 | [`weightedIncompleteClosed`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainLateProofDpIncompleteClosed.lean#L1-L27) has no hypotheses in its statement. Its dependencies do not build from the bare source snapshot. We have no clean build of this theorem here. |

One concrete missing dependency in the last row is
`Uniform2754LateProductRateCellsA0`. Follow
[Certified](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateProductRateCertified.lean#L1-L2)
to [Lift](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateProductRateLift.lean#L1-L2)
to [Checked](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateProductRateChecked.lean#L1-L7).
The third import there has no corresponding source in the
pinned `src/` tree. There is a [generator](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/generators/late_product/WORDS.md#L38-L54)
and the module appears in [the manifest](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/tables/Uniform2754LateProductRateFixed.sha256#L4).
Source regeneration alone leaves the excluded tables and the
Lean proofs to be checked.

Thus 1,139,739,434 uses two paper arguments and a Lean theorem
whose build remains to be supplied. The existing
[`weightedLateAt`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainLateProofDpWeightedClose.lean#L1-L14)
imports the generated `DpSharedRows` and fixes its projected
term at 89,609,654. It cannot supply the tighter premise by
itself. Even with the tighter rows generated, apply the
splitting identity to the three bounds to get the exact sum.

Keep the indicated case's ordinary inputs and change only the
repair, tail and ceilings as follows. In each row the last
column is the least integer margin over G–O after rounding down.

| Case | Repair | Tail | L | M | B | P | Minimum |
|---|---|---:|---:|---:|---:|---:|---|
| 13 | Ra | 92 | 21318 | 40338 | 982 | 186 | 15 (G) |
| 16E | Ra | 168 | 20863 | 50178 | 1090 | 440 | 88 (K) |
| 16E | Rw | 92 | 20944 | 50259 | 982 | 440 | 135 (G) |

Indeed Ra rounds up to 9631, eight more than the rounded Rp.
In 16E the analogue of the §3 slack is now
20863 − 9630.350312428 − 7859.723053819 − 3372 = 0.926633753.
For Rw the difference is 89. Add the difference to both L
and M in §3. Since M−L is unchanged, so is P. The side
condition on the derivative in §4 is still satisfied.
The right side of (6) changes by r times the difference
plus r² times the change in B. Substitution in (7) gives
the stated minima. The raw mean and ledger checks below
still apply. In particular 16E can use both wider allowances
if the 92 tail is available.

## 6. The raw mean and mixed conclusion

In all cases M/s≤40000. Construct
[`LedgerP`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPLedgerP.lean#L26-L36)
for `actualLaw` and `largeLaw` with a=L+1 and dd=B. Its pool
conditions a+dd≤22400 and dd≤3200 hold by the table. The
largest a+dd in the main table is 22293 in case 13, followed by
22281 in case 14. For §5.1 the three values are 22301, 21954
and 21927 respectively.
Supply `mean` directly from M*/s≤40000. For `hc` use B*/s≤B
by s≥1.
Use `lowPos`, `abovePos` and `(rangeCover k n b).le` for the other
fields as in [the ledger constructor](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPLedgerPoint2752LP.lean#L20-L38).
The constructor theorem itself asks for the stronger scaled mean
bound. Only the fields of the structure are needed.

For the early marks [`scaledMeanS`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPAverage.lean#L108-L132)
uses the raw mean and high bounds with the raw header. The
[endpoint check](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPMeanCap.lean#L35-L45)
is unchanged. After multiplying by UG it reads

    40000 r + 1 + 3200 r² + UG·Cap.F w ≤ U/(4s).

Use [`earlyLP`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPEarlyLP.lean#L35-L45)
on the admissible long rows. For short and weak use
[`short_meanLP` and `cleanLP`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPCleanLP.lean#L29-L51).
Follow the [mixed proof](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2752FinalPWitnessOffsetAPinnedSTrueLP.lean#L51-L70).
In its strong long case use §5 in place of `Window.boundOffAT`.
The short case uses the singleton key law as before. In the usable
weak case use the success probability at the **same** fuel as the
witness payment, with the per-request bound of
[Trial §6](Uniform2754WorkerThreeTrial.md#6-fuel-and-the-mixed-conclusion).
The failure law, unit and bridge fields pass to `mixed_horizon`
unchanged. This completes the conditional paper proof.

## 7. Exact checks

From this directory with Python 3.11 or later and assertions enabled,
run the [checker](scripts/Uniform2754WorkerThreeTrialMean.py).

```sh
python3 -IB scripts/Uniform2754WorkerThreeTrialMean.py
out=$(mktemp -d)
(cd ../.. && python3 -B -m generators.CandidateOrdinaryTables) > "$out/grid"
python3 -IB scripts/Uniform2754WorkerThreeTrialMean.py --src ../../src --grid "$out/grid"
```

The first command reads the Lean literal and pooled banks, uses
[the common weights](scripts/Uniform2754WorkerThreeEarly.py)
and checks all the inequalities from the integer inputs in §1.
For the full check use the generators and source files at
[the cited revision](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/generators/CandidateOrdinaryTables.py).
`--src` checks the rows, offsets, fire charges and fuel definitions.
`--grid` checks the [ordinary digest](Uniform2754WorkerThreeReceiptSum.md#4-replay)
and recomputes the selected subtotals. It checks the rounded
complement in each sum, the separate Raw price and all 90
window comparisons including §5.1. The full check produced
identical output under Python 3.11 and 3.14, SHA-256
`7de41da95d58a3690e1caf9aed08f70df03bd6ebc3c659205be991e5765449c4`.
