# Load six in the terminal sum

> **Walk update.** The admission formula in §3 describes the original
> replay. With refined admission all 8,358 seed and 57,456 transfer checks
> still pass and all 252 stored counters agree. The coarser bound here
> keeps its menu hypotheses.
> See [Refined Walk bills](Uniform2754WorkerThreeWalkBill2752.md).

**Paper bound, unrefereed.** Assume `WideFinal.SmallLane.Prices 6 ceiling6`
as specified in §1. Then **joined 5 ≤ 1.217718108 µG**. Here 5 is
the zero-based load index. This is the term of
[Warm](Uniform2754WorkerThreeWarm.md) for six helpers. It includes
the width weights and all four positions. The
[replay](scripts/Uniform2754WorkerThreeSix.py) checks the initial
inequalities, all six counter transitions per width and the 24 stage
prices. The separate [Menu](Uniform2754WorkerThreeMenu.md)
calculation supplies the hypothesis on paper for the specified
guide, rank catalogue and terminal reads.

| Stage p | Width 16 | Width 32 | Width 64 |
|---:|---:|---:|---:|
| 0 | 32,134,230 | 1,922,620 | 15,041 |
| 1 | 197,592,906 | 11,823,728 | 92,503 |
| 2 | 40,126,540 | 2,405,315 | 18,844 |
| 3 | 74,214,742 | 4,476,289 | 35,248 |
| 4 | 138,894,974 | 8,497,277 | 67,899 |
| 5 | 281,254,833 | 18,116,417 | 152,108 |
| 6 | 377,409,903 | 28,199,708 | 266,983 |
| 7 | 0 | 0 | 0 |
| **Billionths of a µG** | **1,141,628,128** | **75,441,354** | **648,626** |

The excess over [fiveReference](../../src/Uniform2754ChainRadiusProofJointShiftForecast.lean)
49–54 is at most 1,217,485,900 billionths. With the three previous
bounds in Warm, the remaining sufficient check is

    Σ_(6 ≤ t.val ≤ 27) joined t ≤ 114.978668324 µG,

equivalently an excess of at most 1.514213743 µG over the references
for loads 7–28. Keep the differences signed. The references give
no bound on the unpriced loads.

Use the source at `ee113a28c82b35999ca111387cd6ee0c3fd856c2`.
Line references below are to that revision. The source definitions
of the load-six inputs are shared with the warm midpoint. The book
generator is discussed in §5. All arithmetic here is external to
Lean. In particular a cited theorem identifies a statement or
proof step in the source.

**Rebuild caveat.** With the common module prefix
`Uniform2754ChainRadiusProofJointShiftLightSix`, the file
`Ceilings` imports `Packed`. [Share](../../src/Uniform2754ChainRadiusProofJointShiftLightSixShare.lean)
imports `Rec16B`. [RecAll](../../src/Uniform2754ChainRadiusProofJointShiftLightSixRecAll.lean)
imports that step and `Rec16C`, `Rec32C` and `Rec64C`. The
[exclusion list](../../tables/EXCLUDED.csv) includes `Packed`
and all four steps. The replay reads the visible ceiling and
counter definitions and checks the inequalities directly.

## 1. The input and the implication

Use [joined](../../src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean)
67–72, [settings6](../../src/Uniform2754ChainRadiusProofJointShiftLightSmallUse6to7.lean)
10 and [Transfer](../../src/Uniform2754ChainRadiusProofJointShiftLightSixTransfer.lean)
42–214. Write q=6, u=16·2^i for i=0,1,2. A window has counts
(k,x,y,z) and tags (tx,ty,tz). The count k is the number following
the target. A [tagged](../../src/Uniform2754ChainRadiusProofJointShiftLightSums.lean)
window has k+x+y+z≤6, tags in 0…3 and zero tag on each zero count.
Call the four-argument [ceiling6](../../src/Uniform2754ChainRadiusProofJointShiftLightSixCeilings.lean)
table P. It has 54 specified entries and zero elsewhere. Its values
use the indicated **floor** after multiplication by
[gridUnit](../../src/Uniform2754ChainRadiusProofJointOwnerGrid22.lean)
30, which is 10⁶·2³²⁰.

Here are all the clauses needed in [Prices](../../src/Uniform2754ChainRadiusProofJointShiftLightSixSum.lean)
38–46. The size clause 6≤7 is immediate. The three others are as follows.

* **Front.** For d in 0…3, any mask m, b≥0 and 0≤r≤6−b
  (truncated subtraction), require [emptyFront](../../src/Uniform2754ChainRadiusProofJointShiftLightTrial.lean)
  42–45 at (r,6,d,b,m,1). Thus for either big flag and 0≤h≤a≤1
  the entry at (a,0,h) of `initialRows` if r=0 or `groupInitial r`
  otherwise must vanish. The count used there is 6−b. Taking b
  from 0 through 6 suffices since b≥6 always gives count and r zero.
* **Live.** Take any w with k+x≤6 and k≤4. For `m ∈ Bands.first d`
  and s≤k, require `cached gridUnit 6 d w s m 0` ≤ P(0,min(|m|,2),k,s).
  Indeed [Bands.first](../../src/Uniform2754OrdinaryHistoryProbePickBandsDirect.lean)
  46 selects d∈m with [due](../../src/Alias29PartialWord.lean) 14–15
  empty at incoming false. A member below d would make its successor
  a due position.
* **Due.** For the same k+x and k restrictions, d∈m, 1≤r,
  s+r≤k and 2r≤k, require `cached gridUnit 6 d w s m r`
  ≤ P(r,min(|m|,2),k,s). Here r is 1 or 2. In both of these
  clauses [cached](../../src/Uniform2754ChainRadiusProofJointShiftLightContract.lean)
  62–63 must be bounded on **every** window satisfying the displayed
  restrictions. The tags and y,z are not restricted to the tagged
  test used for the counter steps.

Take V = [sixSeed](../../src/Uniform2754ChainRadiusProofJointShiftLightSixSeed.lean)
35. For each width take Wᵢ(0)=V and use the six further vectors
from [Rec16](../../src/Uniform2754ChainRadiusProofJointShiftLightSixRec16A.lean)
42–50 or [Rec32 and Rec64](../../src/Uniform2754ChainRadiusProofJointShiftLightSixShare.lean)
45–53 and 104–112. Each vector maps (Boolean h,k) to an integer.
The field at position 2k+[h] in [readCount](../../src/Uniform2754ChainRadiusProofJointShiftLightFourSeed.lean)
35–38 has 48 bits. Multiply its low 35 bits by 2 raised to the
remaining field. Put F₀(s)=V(true,s.base.lit) by
[firstPrice](../../src/Uniform2754ChainRadiusProofJointShiftLightFourPaid.lean)
77–78 and [start](../../src/Uniform2754SmallDueStart.lean) 12–13.

The implication follows by these steps.

1. Section 3 gives `ReadyEnd 6 P V`. The bound in §4 gives the
   six `TaggedCount` comparisons at each width, using the direct
   channel calculation of §2. With the assumed Prices, apply
   `TaggedOK.readyInvoice` in Transfer 162–183 with Wᵢ(0)=V.
   In particular the merged ordinary cost is bounded by Wᵢ(0)(h,k)
   and the initial cost on any marked state s by F₀(s). The latter
   uses the off flag true even when the incoming flag is false.
2. In `table`, `root` and `stage` of Transfer 80–110 these inequalities
   bound the continuation, the root and every stage for any prefix
   input. Then `ticketLe` 113–131 **sums the four positions** via
   `mergedTicket` before using the single bound. Assigning the result
   separately to each position would overcount it.
3. For each i and p take vᵢ(p) from the table above. Section 6 gives
   the second clause of `WidthBound 5 settings6 i Wᵢ F₀ vᵢ`, including
   the weight and conversion to µG. Thus `bill` 192–214 applied to
   the three widths yields

       joined 5 = Σ_(0≤p<8) subtotal grid settings6 5 p
                ≤ Σ_i Σ_p vᵢ(p) / 10⁹ = 1.217718108.

The short route above uses the statements with their table lookups.
Sections 2–4 explain how to carry out the same proof with rank
polynomials in place of the missing lookup data.

## 2. Rank coefficients without a stored table

Use [SixRank](scripts/Uniform2754WorkerThreeSixRank.py). In block b the
four coordinates are numbered 0 through 3. By [FastRows](../../src/Alias29FastRows.lean)
6–9, b=0, b=1 and 2≤b≤7 use top, second and middle respectively, of
sizes R=255,255,1445. Retain multiplicities. Write a for a target word
and I for a subset of the four positions. Let C(S) count helper words
whose ranks are strictly below a in every position in S. Coordinates
outside S are unrestricted. A four-dimensional cumulative sum gives
these counts using threshold aᵢ on S and cap+1 elsewhere. This is
[cnt](../../src/Alias29Chunk.lean) 8–10. In the program digit j+1
holds a rank j, so the prefix ending at digit aᵢ counts ranks < aᵢ.

For the projected target (a,I), freeze the ranks on I and replace
each other rank by cap+1. Identical projections have the multiplicity
in [fastMass](../../src/Alias29PinAllCore.lean) 41–50, since each factor
of `projectAll` puts its rank or the wildcard at that coordinate.
Write X for the survivor indeterminate. Use the center and the four
offer polynomials of [RankLite](../../src/Alias29ContactsPairRankLite.lean)
20–38. Explicitly, with I<j denoting the members of I below j,

    center = Σ_(j∉I) 2^(3−j) C(I<j) + X C(I).

For offer i, start with 16R if i∉I and zero otherwise. In version
v=false add 32 C(I∩{i}). For i<j<4 and j∉I add
2^(4+i−j) C(I∩(i,j)). Finally add 2^(i+1) X C(I∩(i,4)).
The two versions coincide in the center. For the two halves sum
the offers in each half after removing coordinates below
`starts u b`. Denote the two sums by L and H.

For a demand mask t put E₀=2|t∩{0,1}|, E₁=2|t∩{2,3}|.
With k followers, e early and l late entrants, take zero if
E₀>e, E₁>l or t uses a removed coordinate. Otherwise take

    (e)_{E₀} (l)_{E₁} · center^k L^(e−E₀) H^(l−E₁)
       · 2^(4−|t|) ∏_(i∈t) 128R (16R+offer i),                    (1)

where parentheses are falling factorials. This is `calcTerm`
46–59. For an output word m, sum over all targets and I⊇m
with sign (−1)^(|I|−|m|). By `calcOrient` and `calcSum` 61–67,
[sumLite](../../src/Alias29ContactsPairRankLiteEq.lean) 31–35,
[rankEvalEq](../../src/Alias29ContactsPairRankEval.lean) 46–49 and
[SignedCode](../../src/Alias29ContactsPairSignedCode.lean) 26–51,
the coefficient of X^s is `unitCoeff u b k (lanes e l) t v m s`.
Indeed the signed evaluation is the integer encoding of the
nonnegative panel polynomial. Evaluation at one plus its value at
one reveals its coefficients. In particular signs are applied
before decoding. Call the false and true versions Pₛ and Tₛ here.
[thinSmaller](../../src/Alias29ContactsPairThin.lean) 36–39 gives Tₛ≤Pₛ.

The program can use a common stride X=2²⁵⁶. At X=1 each offer is
at most 64R, the center at most 16R and each half at most 128R.
Each nontrivial reserve in (1) is at most (128R)² and uses two
entrants. The product of falling factorials is at most 6!.
For k+e+l≤6, even the sum of absolute contributions over all
16 projections, R targets, 16 words and both versions with factor
eight is bounded by

    16R · 16 · 6! · (128R)^6 · 16 · 16 < 2^142.

Thus there is no carry between coefficients of the nonnegative
result. The same estimate covers unsigned evaluations that use
only the empty projection.

**Counter rate.** Let i be the incoming bit, j the seen bit and
h the outgoing bit. Sum over m with final bit h. Use
t=(i,m₀,m₁,m₂). For nonempty t add Pₛ+Tₛ. For empty t add
8Tₛ+4(Pₛ−Tₛ) if i or j or h is true, zero otherwise.
These are exactly the three [channels](../../src/Alias29ContactsPairChannels.lean)
11–20 and 38–41 selected by `markNext`. At e+l≤5 this gives
`taggedLine` in [TotalMode](../../src/Uniform2754ChainRadiusProofJointShiftLightTotalMode.lean)
23–24. For e+l=6 replace the signed evaluation by R copies of
(1) with I empty. Then k=0. The four terms of
[broadQuote](../../src/Uniform2754ChainRadiusProofJointShiftBroadKernel.lean)
36–48 sum to the same rule with those new Pₛ,Tₛ. Here the
nonempty case gives 2Tₛ+(Pₛ−Tₛ). The empty case requires j or h.
This is `upperTotal` by [quickRead](../../src/Uniform2754ChainRadiusProofJointShiftLightFree.lean)
34–42 and [Run](../../src/Uniform2754ChainRadiusProofJointShiftLightSixRun.lean)
37–46. In either case `kindAt` in
[GatherKind](../../src/Alias29ContactsPairGatherKind.lean) 10–13
only identifies blocks with the same alphabet, radix and start.

**Why the substitution suffices.** With a complete registry,
[loadFieldEq](../../src/Alias29ContactsPairGatherLookup.lean) 29–31
makes `cachedLine` equal to `taggedLine`. To avoid that dependency
use `taggedLine` directly in the small branch of Run 48–50 and
100–102. At line 63 use `modesBound` (TotalMode 30–48), which
ends at that very sum. The proof at 64–69 for six entrants is
unchanged. All subsequent operations through `lineCostLe` are
nonnegative multiplication, addition and exchange of finite sums.
This proves the inequality for the direct rate. Use it throughout
the counter step, root and stage of §1. The proof of the bound
then needs no registry equality or excluded recurrence file.
A formal implementation of this route would need to make the
substitution throughout those definitions and proofs.

## 3. Checking the seed against the 54 ceilings

For the common input to the seed and the steps, put D=den(u,b),
N=num(u,b) as in [Initial](../../src/Alias29ContactsInitial.lean)
7–14 and U=D/2048. Use variables A,B for early and late entrants.
Compute the product M of the following factors.

* A follower or a count of age one contributes 1.
* For age two use 1 + U·a·([a=4] A+B).
  For age three use 1 + U·(aA+B). At each age with count n and
  tag t, use a=1,2,4 respectively with multiplicities
  n−min(t,n), min(t,n)−[t=2], [t=2]. The second subtraction is
  nonnegative on the tagged inputs. This includes t=3.
* Use 1 + cA + dB for each of the 6−k−x−y−z spares.
  Here c=U if z=4 and N otherwise. Take d=U if y=4 or z=4,
  N otherwise.

These are [integerBlock](../../src/Alias29ContactsPairUnit.lean)
12–15 and 44–47 with [palette](../../src/Alias29ContactsPairPalette.lean)
13–16 and [boostSpare](../../src/Alias29ContactsPairGate.lean) 15–17.
The [enter](../../src/Alias29ContactsPairTariff.lean) rule at 15–19
allows age-two early entry only at a=4. In `capCode` the base
1+M(1,1) separates coefficients. Equivalently take A=2¹¹² and
B=A⁷, since total degree is at most six and M(1,1)≤(1+8U)⁶<2¹¹²
for every width and block used. Write M[e,l] for the coefficient
at position e+7l.

Now take b=7, u=16. With off flag h and c=k+e+l≤4 put

    C(k,e,l,h) = Σ_(m,t,s) basisWeight 16 k (lanes e l) t m s
                              · P(|t|,min(|m|,2),c,s).

Sum over both masks, 0≤s≤c, s+|t|≤c, 2|t|≤e+l, with t
nonempty if h. By [Pool](../../src/Uniform2754ChainRadiusProofJointShiftPool.lean)
29–30 the weight is the sum of the two §2 coefficients for
demand t and output m, multiplied by four when t is empty.
This is `collect` in [SixSum](../../src/Uniform2754ChainRadiusProofJointShiftLightSixSum.lean)
69–77. [SixEntry](scripts/Uniform2754WorkerThreeSixEntry.py) first
buckets (1) by I, then subtracts the bucket with bit j from
the one without it for j=0,…,3. Expanding these four differences
gives exactly the signed sum over I⊇m. Group by min(|m|,2)
only **after** the differences.

For each window and h, sum over e,l≥0 with k+e+l≤4 and
k+x+e+l≤6. The test is

    Σ M[e,l] · 4096^(6−e−l) · 23120^(6−k−e−l) · C(k,e,l,h)
        ≤ V(h,k).                                                   (2)

This is the [row weight](../../src/Uniform2754ChainRadiusProofJointShiftRow.lean)
24–29 times the collected price, with the two cutoffs in Transfer
132–143. When k>4 the sum is empty. Enumerating k,x,y,z with
sum≤6 and the allowed ty,tz gives 1,596 windows after dropping
tx. It has no occurrence in (2). Counting one value at x=0
and four otherwise gives 4,179 windows. Both flags pass in each
case, proving the finite inequalities of `ReadyEnd`. This is a
direct calculation of the statement of
[sixEntry](../../src/Uniform2754ChainRadiusProofJointShiftLightSixEntryAll.lean)
43. It bypasses the intermediate payment schedule and still uses
the ceiling table P as given.

## 4. Checking the six counter transitions

For block b, follower count k, bits i,j and a fee vector F
define the line sum

    L(M,F) = Σ_(e+l≤6−k−x) M[e,l] D^(6−e−l) (16R)^(6−k−e−l)
              · Σ_(s=0,…,k+e+l) Σ_(h=0,1) rate(e,l,i,j,s,h) F(h,s),

where the rate is from §2. This is the sum of Run 100–113
over n=e+l. [SixFlow](scripts/Uniform2754WorkerThreeSixFlow.py)
precomputes these dot products before supplying M. For each
b=6,5,…,1 and each bit i take j=true, F=Wᵤ(6−b).
Here the subscript u on Wᵤ gives the width itself. Thus W₁₆,
W₃₂,W₆₄ are W₀,W₁,W₂ from §1, respectively. Test

    L(M,F) ≤ Wᵤ(7−b)(i,k).                                        (3)

The domain of `TaggedCount` in Run 146–149 is exactly the 1,596
windows above, with tx=0. Thus there are 3·6·2·1,596 = **57,456**
comparisons. All pass. As a second check, maximize the left side
at fixed u,b,i,k. For a positive maximum v put
d=max(0,bit_length(v)−34) and compute 2^d ⌈v/2^d⌉. This reproduces
all 201 positive right sides. The other 51 are zero with zero
maximum. In particular Wᵤ(6)(true,k)=0 for all k and all widths.
The proof of (3) uses the integer comparisons directly.

## 5. Replaying the prefix

[SixPrefix](scripts/Uniform2754WorkerThreeSixPrefix.py) uses the
833 tuples (k,x,y,z,f,g,h) of [allMarked](../../src/Uniform2754ChainWarmProofTraceFrame.lean)
75–84. They have k+x+y+z≤6 and the last three fields are bits
bounded by x,y,z respectively. These are smaller tag ranges than
in (2)–(3). For setup S the prescription at step r on a marked
state s is the integer

    Vᵣ(s) = S.state r s + S.old r s.base.lit.

In particular the carried amount is included **at each state**
with that follower count. This follows from
[prescribed](../../src/Uniform2754ChainRadiusProofJointShiftMass.lean)
57–65 and [binding](../../src/Uniform2754ChainWarmProofTraceLightBridge.lean)
37–45. For the thresholds in §1 and
[grid](../../src/Uniform2754ChainWarmProofTraceReady.lean) 34–38,
these are the three [load-six setups](../../src/Uniform2754ChainRadiusProofJointShiftLightSmall6.lean)
18–32. Each uses its width-specific first book and then the same
middle book.

**Book computation.** In [TraceGenerate](../../src/Uniform2754ChainWarmProofTraceGenerate.lean)
29–66 the six columns are the two coefficients of each of three
linear polynomials. They are the center, L+H and H of §2. Phase
zero takes v=true and phase two takes v=false. Indeed the extra
term in offer i is phase·16 C(I∩{i}). Thus the same projections
suffice for all eight books in [TraceBooks](../../src/Uniform2754ChainWarmProofTraceBooks.lean)
8–15 used here. Summing by equal rows preserves the multiplicities
of the terms of [TraceCore](../../src/Uniform2754ChainWarmProofTraceCore.lean)
13–24.

Use [TraceQuote](../../src/Uniform2754ChainWarmProofTraceQuote.lean)
9–46 for each layer l and 0≤t≤n≤l≤6. Only the first output mask
is read, because `Packet.entries` and `Light.top` index the two
fields at 2j,2j+1 for j≤l and omit the odd field at j=l.
Form the signed sum, with sign (−1)^|I|, of

    center^(l−n) (L+H)^(n−t) H^t.

Take the coefficient at j for phase zero and half the increment
from phase zero to two for the second field. More precisely use
the two nonnegative differences of the positive and negative
**digit totals** at TraceQuote 43 and 45, with denominators d
and 2d respectively, d=R(16R)^l 4096^n. Multiply by 2⁵⁰⁰,
round up, then round up to 25 significant bits. This is `encode`
followed by `amount`, including a possible carry into the next
exponent. Each half is at most 128R at one, so (L+H)(1)≤256R.
The two unsigned evaluations at one therefore sum to at most
2·16R·(256R)^l < 2^560. Each coefficient fits before subtraction.
The odd field at j=l is zero.

### Width of each book row and of the accumulated stock

The following argument applies to the books through degree 28.
For a four-bit mask m and target word, [grid and ranks](../../src/Uniform2754ChainWarmProofTraceGenerate.lean)
14–42 count the words strictly below in the selected coordinates.
Indeed each prefix step adds along just one digit, and a selected
zero digit forces the result to zero. Thus 0≤f[m]≤R and f[0]=R,
with multiplicities. In [entrants](../../src/Uniform2754ChainWarmProofTraceGenerate.lean) 44–55 let
ν be the phase parameter n. For one retained position i≤3,
sum the stop and carry contributions at X=1. They are at most

    R (16 + 16ν + Σ_(i<j<4) 2^(4+i−j) + 2^(i+1))
       = (32+16ν) R.

The sum in the middle is 16−2^(i+1). The term j=4 uses
the carry weight 2^(i+1) and no higher bit of m can be set.
Any omitted stop term only lowers the sum. In the first eight
books ν∈{0,2}. Each half contains at most two positions,
so L(1),H(1)≤128R and **(L+H)(1)≤256R**. Removing more
initial positions preserves these inequalities. In the last
book ν=1, giving 96R per half.

The center at one is at most (8+4+2+1+1)R=16R. Thus the
sum of all six fields in [row](../../src/Uniform2754ChainWarmProofTraceGenerate.lean) 58–66 is
at most (16+6(32+16ν))R. For ν=0,2 and R≤1445 this is
at most 578000. For ν=1 and R=2025 it is at most 615600.
In particular the test against 620000 succeeds and each
20-bit digit fits. [histogram](../../src/Uniform2754ChainWarmProofTraceGenerate.lean) 70–81
accumulates at most R≤2025 copies in any 11-bit frequency.
This proves the row claim independently of the order in
which the histogram assigns indices.

For the original 560-bit fields one can also use the existing
coarser proof. Apply [link and good](../../src/Uniform2754ChainWarmProofTraceLink.lean) 31–101 to
each catalogue in the [book selection](../../src/Uniform2754ChainWarmProofTraceGenerate.lean) 88–112.
Unfold [stocks and fold](../../src/Uniform2754ChainWarmProofTraceQuote.lean) 15–19 to identify their
composition with [mass](../../src/Uniform2754ChainWarmProofTraceCore.lean) 36–42. At k+m+t≤28,
[groupBound and groupEval](../../src/Uniform2754ChainWarmProofTraceCarry.lean) 75–99 bound the
unsigned group polynomial at one by 16 · 2025 · 620000^28
and identify its evaluation at the base with the stock sum.
Twice this bound is strictly below 2^555 by arithmetic, as checked by the stocks replay.
The Lean comparison uses [base](../../src/Uniform2754ChainWarmProofTraceCarry.lean) 22,
equal to [ChainRimPack.scale](../../src/Uniform2754ChainRimPack.lean) 108, or 2^560. Apply
[groupOne and groupPlus](../../src/Uniform2754ChainWarmProofTraceCarry.lean) 101–122 to the
single sums p,a and the two sums r+a,s+p in `estimate`.
Hence the digits at [TraceQuote](../../src/Uniform2754ChainWarmProofTraceQuote.lean) 36–45 are
the corresponding coefficient sums before subtraction.
The sharper 256R bound above justifies the smaller fields
in [High regions §2](Uniform2754WorkerThreeHighWalk.md).

For a separate finite check run the following from the
repository root.

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeStocks.py
```

[Stocks](scripts/Uniform2754WorkerThreeStocks.py) uses strict
comparisons between alphabet words and sums over supersets
to compute f. It packs and reads back the six fields and
frequencies, then compares the full multiset of three forms
in each bin to the replay. All 144 bins agree, representing
103,120 target and mask pairs with multiplicity. The largest
(L+H)(1) is 369920 for the eight prefix books and 388800
for the last book. This check is independent of the cumulative
grid used by the rank code. Both paths read the same alphabet.

### State recursion

Use [TraceLight](../../src/Uniform2754ChainWarmProofTraceLight.lean)
66–106 and 120–182. At step 0 take the digit for l,k,f from
`digits`, multiply by choose(6,l)·(u−1)^(6−l), scale by
2¹⁹²/(u⁶·2⁵⁰⁰) and round up. Apply both threshold tests in
[Flow.start](../../src/Uniform2754ChainWarmProofTraceFlow.lean)
50–56. Sum the discarded products **before** the scaling and
ceiling for `old 0`. The two digits for l=0 vanish.

For each of the next six steps use (a,b)=`Setup.age u r`.
For fixed k,x,y,f,g sum the following over the old z,h fields,
with w the current kept integer and p=6−k−x−y,

    w a^z (1+4X)^h (1+2X)^(z−h) (a+bX)^(p−z).

This is [foldAge](../../src/Uniform2754ChainWarmProofTraceAgeIntake.lean)
14–25. Each coefficient is divided by a^p with upward rounding.
To implement [feed](../../src/Uniform2754ChainWarmProofTraceIntake.lean)
11–20 take the digit at j and choose i≤g and v≤y−g.
Multiply by 4^i choose(y−g,v) 2^v. The destination row has
l=k+j+i+v, previous counts x,y−i−v and bits f,g−i, with
n=j+i+v, t=i+v. This is exactly the change of variables
inverse to the arguments of `feed`. In particular choose(g,i)=1
since g is a bit. Multiply by the book coefficients at l,n,t
and sum over incoming digits and choices. For each new follower
count and bit take the ceiling after division by 2⁵⁰⁰.

The assertions on the unsigned sums before these two digit reads
ensure separation in the 1,024-bit fields. At the second read
there is also room for the rounding increment as in
[Packet.fee](../../src/Uniform2754ChainWarmProofTracePacketCore.lean)
26–28. Keep the entries at or above the late threshold. The
discarded total at each follower count goes into the next `old`
together with the rounded `projection` on the preceding `old`.
For each old count l the projection uses `share (6−l)` and
the maximum over t at fixed n in `top`. The term `spill`
is zero since 6≤9. Thus induction gives exactly Vᵣ, including
the cutoffs. The 21 sums of V₆ at fixed k,u agree with
[SixMass](../../src/Uniform2754ChainRadiusProofJointShiftLightSixMass.lean)
10–62. All V₀,…,V₅ fit in 192 bits.

## 6. The width and stage ceilings

Use the denominator in [Deck](../../src/Uniform2754ChainRadiusProofJointShiftDeck.lean)
34–36. Put D₇=4096⁶·8·23120⁷·gridUnit by
[Row](../../src/Uniform2754ChainRadiusProofJointShiftRow.lean) 22.
For b=6 down through 0 put

    D_b = den(u,b)^6 · 8 · (16·radix b)^7 · D_(b+1).

This is [advanceUnit](../../src/Uniform2754ChainRadiusProofJointShiftCharge.lean)
10 and [rollUnit](../../src/Uniform2754ChainRadiusProofJointShiftRoll.lean)
11–13. The following three cases use Transfer 42–67.

* **Stage 0.** Sum V₆(s) F₀(s) over the marked states and divide
  by 2¹⁹² D₇. Since F₀ depends only on k, grouping V₆ by k gives
  the same sum using the 21 published totals.
* **Stages 1 through 6.** Put b=7−p. Group V_(b−1) by
  [young](../../src/Uniform2754ChainWarmProofYoung.lean) 26,
  which drops z,h alone. For each such key put r=6−k−x−y.
  The two 192-bit fields per z in [encodeYoung](../../src/Uniform2754ChainRadiusProofJointShiftLightStore.lean)
  53–58 and 82–91 recover the two tagged values by §5. With
  U,N as in §3 start at the z=0 value. For z=1,…,r use

      M ← M(1+N(A+B)) + (1+U(A+B))^(z−1)
           · (v₀(1+U(A+B)) + v₁(1+U(2A+B))),

  where v₀,v₁ are the masses at z with h=0,1. Finally multiply
  by (1+UB)^(y−g) (1+2UB)^g. This is
  [AgeWords.packed](../../src/Uniform2754ChainRadiusProofJointShiftLight.lean)
  5–26 at A=2^(198+14(r+y)), B=A⁷, by
  [incoming](../../src/Uniform2754ChainRadiusProofJointShiftLightStage.lean)
  55–64. Both 1+3U and 1+2N are ≤2¹⁴. The sum of the initial
  masses is below 2¹⁹⁸ since there are at most 13, each below
  2¹⁹². Thus the product at (1,1) is less than A, and total degree
  is ≤r+y≤6. Read the coefficients as in §3. Sum the line sums
  L(M,Wᵤ(6−b)) with both input bits false over these young keys
  and divide by 2¹⁹² D_b. This counts each key once.
* **Stage 7.** At the binomial root the window is (k,0,0,0)
  with zero tags. Since num(u,0)=0, M=1. The input bits are
  both false. For e=l=0 a nonempty demand t has no pair of
  entrants, so (1) vanishes. For empty t and h=false the rate
  is zero by §2. For h=true the continuation Wᵤ(6)(true,s)
  is zero by §4. Hence every summand is zero, before multiplying
  by choose(6,k)(u−1)^(6−k) and dividing by u⁶D₀.

For every case multiply by
`10^6 · Load.commonPrice i 5 · Load.unitCap i`. The
[inputs](scripts/Uniform2754WorkerThreeSixInputs.py) use exactly
the weight derivation of [Early §2](Uniform2754WorkerThreeEarly.md)
at q=6 **without** T=2²⁰. In particular
[commonPrice](../../src/Alias29Normalize.lean) 7 and 24 reads
entry **6** of the pooled list. Each table entry is the ceiling
of 10⁹ times that weighted price. There is one unit cap and no
rounding between the four positions.

## 7. Reproduction

Run in this directory with assertions enabled.

```sh
python3 -IB scripts/Uniform2754WorkerThreeSix.py
```

[SixInputs](scripts/Uniform2754WorkerThreeSixInputs.py) checks the
source hashes for the counters, starting fee, ceiling table, settings,
prefix digits and follower totals. The [pooled](scripts/Uniform2754WorkerThreeDeep.py)
and [alphabet](scripts/Uniform2754WorkerThreeEarlyWords.py) readers
check the other inputs. No generated table files are needed.

The output includes SHA-256
`001e7fc234103585dfddc927c8ff4b0721315043cf7bcbd69ad81f1b15d0f7ab`.
Each hashed line contains width, stage, the exact weighted rational
and its ceiling in billionths, with single spaces and LF. Rows are in
width order then stage order. The rational uses the `Fraction` string format with decimal
integers and a slash unless the denominator is one. Python 3.11 and 3.14 gave identical output.
Elapsed times were 5.42 and 5.41 seconds, peak resident sizes
58,114,048 and 60,817,408 bytes respectively.

As a cross-check I also used the [midpoint generator](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/generators/Uniform2754WarmBooks.py).
The generated inputs matched both [published hashes](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/generators/warm/Books.sha256).
All 8,144 histogram entries across the eight books, all seven
marked mass vectors per width and all 24 exact prices agreed with
the direct computation. A further comparison with the surviving
lookup source gave 10,080 matching fields, all zero in the range
tested. The maxima in §4 give the check on positive counters.
For the Prices hypothesis in §1 also run the
[menu check](Uniform2754WorkerThreeMenu.md#7-check).
