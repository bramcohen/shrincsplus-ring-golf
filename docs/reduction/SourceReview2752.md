# Source review of Z, W1 and A4 at 2,752

Reviewed against main `4b949e11e`. This is a paper review of the source
identifications in [OpenMath §6](OpenMath2752.md). The ticket identities
need a support hypothesis and a correction at height zero. Neither
changes the evaluator on installed inputs. Numerical upper certificates,
machine refinement and kernel checking remain separate obligations.

## GroupedPair §5.1 and §5.4

In the following, short module names RimX denote Uniform2754ChainRimX.
Use [RimBooks.shelf](../../src/Uniform2754ChainRimBooks.lean) and
HistU16B8N1.catalogue with unit 2^500. To reproduce the source comparisons
from the root, supply the directory containing the omitted Hist and
RimArithmeticEndExact78 modules.

```sh
python3 -I -B docs/reduction/scripts/SourceReview2752.py TABLE_DIR
python3 -I -B docs/reduction/scripts/warm_policy_2752.py
```

Without TABLE_DIR the public replay reconstructs just the 144 rank
histograms and prints their digest. The installed comparison gave
`51838aec60796eeaa1de2d97efbed5d63ec6034c5ec7a1d7420862b3d720ab4c`.
The root and price checks require the omitted tables.

The [checker](scripts/SourceReview2752.py) decodes the bucket literals by
RimHist.asLines (six 20-bit coefficients per row) and extractBin (11-bit
frequency). All 144 histograms match, comprising 16 masks for each of
the eight phase books (three widths at one and a shared seven, phases
0 and 2) and final phase 1. It compares multisets with multiplicity
after coalescing identical triples. Bin order is irrelevant to totalRows.
For both zero books it checks all 868 root digits including true at
the right endpoint. These comparisons use the installed frequencies,
so they do not require regenerating the catalogue from the path alphabet.

Here is the algebra taking those comparisons to [lanes](../../src/Uniform2754ChainRimAction.lean).
At K=k+n, l=n−t, the coefficient at j+cell K l t in a triple's Kth
power is

    choose(K,t) choose(K−t,l) [Y^j] C^k A^l B^t.

Indeed the three offsets are 0, K+1 and (K+1)^2, with follower
exponent at most K. Setting the third line to zero is harmless at t=0.
The two binomials cancel the same factors in RimSigned.unitScale
**before** rounding. The residual divisor is
D=radix·(16 radix)^K·4096^n. The raw digit extraction is safe even
before cancellation. Across a bucket the sum of coefficients is
bounded by radix times the Kth power of the largest sum of six
fields. Equivalently use the installed Bucket.limb lemma. In the
cancelled calculation a single line sum is at most 2^19, so
2025·2^(19·28) < 2^560. RimSigned.signAt gives zero unless m⊆x,
then mixSign is (−1)^|x∖m|. The four successive subtractions in
RetainSat.triples and MenuRank.extract implement precisely this sum.

For signed results A₀,A₂ the two fractions are positive parts of
A₀/D and (A₂−A₀)/(2D), with the second zeroed at j=K. Final uses
A₁/D. RimBook.upwards rounds the positive part up. At shift e=32+8n
with n<26, e≤500, so rounding a rational up first at 500 and then at
e gives the same answer as rounding directly at e (nested grids).
For seven maximize the flag sum over t. For eight bound each fixed
t at each output by its own maximum before summing pulse outputs,
then round once. This dominates any common t. At zero n=t=0 and
m=∅, so only the center lines enter the digit check.

By [pooledWeight_cross](../../src/Uniform2752LightWidthWeight.lean)
and billWeight_eq the weight is
10^6 npos·pooled·acc·2^127·slots/(2^200 Zm).
Short2755 gives npos/2^18 as the coefficients of
(960+32X)(312+100X), acc·2^127 as
2^81·39·135·255^15·⌊2^62/255^6⌋·4002/2^129.
Alias29Distinct gives 29 slots = 745,820,828 and Windows93 gives
the subtraction in SixInputs.weight. Load.pooled uses index q.

Expand [OffsetAction.sweep](../../src/Uniform2754ChainRimOffsetAction.lean)
against a nonnegative continuation. The root has ℓ>0, no old ages,
and current at zero is one. Every positive entrant count has zero
charge since both entrant lines vanish in every zero bucket. Use the gate
from entry and the zero-book lanes. At one the free draws number n₁.
At two the width enters only through current and the incoming mass.
The free population F=q−ℓ−n₁ is determined by the state. Multiplying
the two current powers by (u−1)^(q−ℓ) from rootMix gives
u^(n₁+e)(u−1)^(F−e), with e≤F. All three choose factors are unchanged.
Thus finite distributivity permits summation by state and e before the
common second lane. Dual selections retain their two binomials and
4,2 rates. Round each destination up only after that sum. At steps
3…6 the maxima of current are 31/30,481/480,1,1 by Alias29ContactsInitial.
For each step, expand the scan, multiply the entrywise inequalities
by the nonnegative continuation and sum. This proves the fourfold
comparison by induction. Both offset scans still test n<26.

For [RimBridge.nums](../../src/Uniform2754ChainRimBridge.lean) put
a_j = lookup candidate78 c at j. Induction by Pascal gives
read (power i a) 0 = Σ_{j≤i} choose(i,j)(−256)^(i−j) a_j.
Take the positive part **after** the signed sum. The checker compared
this expression with successive differences for 159 entries (51 zeros).
The sorted decimal lines with a final newline have SHA-256
`671e4e17b019fc6ec81b3d97e949d9d8fb350e58b25542924e6d98ad10c90dae`,
the RetainSat.MOMENT_DIGEST. EndExact78 source SHA-256 was
`6e80accf192bffcb2143d7c018ba27c2f2b2c1db450d36d3186e3b9f11d4436b`.
All 159 regenerated entries agreed individually and passed the inequality.
Append `--replay` to repeat that comparison.
For certification use candidate78 directly. Set d=(1020·32400²)^79·256^i
and t=⌈2^74 nums/d⌉. Then d t ≥ 2^74 nums, including zeros. No
digest equality is needed as a proof premise. Beyond row five use pulse0.

## GroupedPair §5.2–3 and TicketChainBound 1.1–1.2

[RimOffsetTerminal.terminal](../../src/Uniform2754ChainRimOffsetTerminal.lean)
uses C=q−K−b, a=eight.base.two−late and f=eight.two−hit.
In RimAges.five the first a factors therefore distinguish f fours
and a−f twos. Among the remaining N=C−a take first the marked fours,
then twos, then ones. The two minima defining y and l are exactly
truncation of that sorted list. Replacing oldBound by the sum for all
d adds bonuses, so only increases those order statistics.

Expand each binomial as a choice of labelled positions. At eight the
surviving age-two bonuses selected by dualScan already receive their
rates. For each position selected by the free scan that carried a
previous age-three bonus r, remove that bonus from the sorted list.
If inside the first N it is replaced by a rate s≥1, and
1+rX ≤ r(1+sX) coefficientwise. Outside the first N the result
follows from r≥1. Iterate, paying r on the free selection. The list
now has exactly the true survivors' rates. This argument also works
for N=0. After expanding the assignment factors, each selected old
position has paid its rate once, regardless of destination. Choose
n of r old selections for seven, then b of the remaining d=r−n+i−l
(including i−l age-one selections) for eight. This gives choose(r,n)
choose(d,b), n,b≤25. The other p=d−b selections retain 2048^(−p).
The assignment label choices a↓s and the price mix remain outside.
For fixed masks these bounds hold before any maximum. Nonnegative
coefficients allow the separate maxima in the coarse case, while the
fine case sums the actual mask terms.

The installed natural rows are in [RimStack](../../src/Uniform2754ChainRimStack.lean).
For both ticket theorems require

    ∀ n s j, (n < s ∨ n < j) → x n s j = 0.

Without this, take x(0,0,1)=1 alone, D=1, and constant push
(1,0,0,0). The input polynomial is zero, but the output contains XY.
This also refutes the rear statement for unrestricted tables. For an
actual nonzero stay coefficient the same example gives its multiple
of XY. Restrict to the displayed support or use full coefficient
series. oneTicket satisfies the restriction, addition and chargeN
preserve it, and every push increments n by one and each other
index by at most one. Consequently every reachable suffix satisfies it.

Read [push](../../src/Uniform2754ChainRimTickets.lean) at degree n+1.
On the supported subspace a constant push multiplies by
X(a+bY+cS+dSY) modulo X^(D+1), since the two zero tests suppress
exactly negative source indices. Empty supports in earlyI/lateI
give the zero operator. chargeN multiplies by a scalar. Induct on
fuel in [cook](../../src/Uniform2754ChainRimCook.lean), generalizing
h,k and suffix. Every return of x has multiplier 1. Draw is a sum
of scalar times push times child multiplier. In split, many gives
the mth power by induction on m, applied either to x or the lower
child. Thus the whole multiplier is obtained by substituting oneTicket.
The same induction proves additivity and scalar linearity even with
degree-dependent pushes, and preservation of a zero degree-zero slice.

For front read s=0. advanceCost ignores n. Fold iLayer from the
right over earlySlots, then initialFees gives the near term plus
the far term times X·2^32(max(1024,2 pad)+2Y). Indeed the anchor
has one option containing zero and lag 9 for the edge reuse rate
(Alias29PinFlexDelay.lag). Only D−1 far degrees are read. For rear
split off x(0,0,0) oneTicket. On the remainder all degree-zero
inputs vanish so every rateTicket can use ordinary pad, including
inside many. This proves the fresh plus ordinary formula. finalRows
substitutes the singleton floorDue only for isolated 4,8 and otherwise
folds menuSlots from the right. The empty fold returns oneTicket.

**Fuel correction.** RimGuide.program has depth, fuel7 and fuel8
**521**, not 512. At h=0,k=1,fuel=1, stamps with the installed rule
draws over the empty set, hence returns zero, not the unit claimed
in TicketChainBound Lemma 3.0. The same holds for empty live bands.
Test k=0 first (return x), then h=0 at positive residual (return zero
for positive fuel). At positive height either draw decreases k by
at least two, or split descends in height unless it terminates.
Thus ceil(k/2) plus the number of positive levels at or below h
strictly decreases along recursive edges. For k≤512 and at most
eight levels even 512 suffices. RetainSat.slot_rows already returns
the empty dictionary on exhausting levels at positive residual.

RimGuide indexes the 12 slots as d, 4+i and 8+i. WarmPolicy2752
selects a ten-bit index at log₂(h+2) (h+4 for slots 10,11), then
the two bits at 2(r−1). The policy command above compared 1,091,584
actions and reproduced WarmPolicyData2752 byte for byte. Code 1 draws,
2 splits at ceil(r/h), 0 stops. Draw multiplier is ceil(2^32 min(v,r)/r)
and the split multiplier is ceil(2^(32m)/m!). The descending Horner
loop implements many, with m>q disappearing by degree.

RimStack.cif scales the first pair by 1024 and the marked pair by
1024·2048. RimDuplex.endPair divides fresh by 2048. For each ticket
the stay field is therefore 1024 times the option count, and
the follow field is 2^(10+j−lag) using the edge lag for options
containing zero. For firstMenu sum over depths and allowed offsets.
For the other slots group equal credits and add both fields, weighting
the marked copy by firstCharge 2 (age−3) age, age=4+i+j for rear.
This is zero below 9 and 2^(11−max(9,age−3)) otherwise. Apply padded
after summing, separately to both pairs. The ordinary pads are 170
front and 104 rear, or max(104,32+6(q−1)) for big. Only the rear
degree-zero pad is 12. These give factors 2^(42n+11s).

RimWarmMasks.sharedRaw pools front by cardinality at q≥13 and big,
rear at q≥13 and (big or s≥4). For nonisolated masks lastKey is
(0,card), hence only empty shares the empty key. For isolated masks
the pooled second coordinate is popcount(band h)+[v=8]. At q≥13
the keys 6…9 have distinct first coordinates outside the used group.
At smaller q no pooling occurs. RimWarmLibrary.joint passes count K
and terminal's limit, h through five then min(q,blockLimit h),
with the rear argument capped at 11 by the library. In the overlap
e=p−λ+s, the empty rear requires e=s=u=0, forcing λ=p and r=0.
The resulting fee is p! x(p,y)/2^(53p), including the assignment
divisor. Take nonempty maxima separately within each region before
rounding. No assumption about strictly positive nonempty degree is needed.

## WalkReceiptCorrection

Take widthCost as the eight-piece sum in [WalkPort](WalkPort2752.md)
and piece from [RetainSourceDefs2752](../../src/RetainSourceDefs2752.lean).
Assume the six Stored hypotheses of finalStage_ungrouped_p, the indicated
width and 6≤q≤28. The claim about the evaluator is conditional on those
hypotheses. It does not require computing the receipt ceilings.

At b=0, origin has window (ℓ,0,0,0,0,0,0). In RefinedGate.integerBlock
the spare factor is one because num u 0=0, so incomingWord has only
digit zero. At e=l=0 any nonempty input mask in
[calcTerm](../../src/Alias29ContactsPairRankLite.lean) needs at least
two entrants on one side by roleCount, making its falling factorial
zero. In modeQuote, i=seen=false and a=c=r=false require out=true.
At the next block i=true. For all three kinds starts u 1 is positive
so reserve on bit zero is zero at every threshold. This kills both
gathered (via freeAt) and broadQuote (via baseSum of freeAt),
independently of how many entrants arrive. Thus every two-step
continuation is zero. Summing finalRoot under the binomial in
[finalTicket](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean)
gives X₇=0. No division argument about deckUnit at zero is necessary.

For b=1…6 the non-direct denominator is 2^192 L_b, the walk length
after its start is 6−b, and prescription index is b−1. Use the
ungrouped lemma to expand the start over allMarked including debt
at each matching state. Take M from the original start, and the
transition window from young. These are different arguments.
For p=0 the direct term uses P₆ and bits false,true at the full start.

The palette and spare factors are linear of total coefficient mass
at most 1+8·4032 (den/2048≤4032 and num≤den/2048). Their product
has degree ≤q and mass <2^(16q). The radix is one plus the mass,
so the bivariate digit e+(q+1)l has no carry or alias. This supplies
the unscaled bound for vectorCostEq. In slicedBill at total n use
e=0…n and l=n−e. In slicedCost multiply by
den^(q−n)(16 radix)^(q−k−n) and pass h,true. [fullStep](../../src/Uniform2754SmallDueWindow.lean)
has rem=min(y,q−x−(k+n)), counts s,k+n−s,x,rem. The guard and
s≤k+n ensure total ≤q. The zero tags are preserved by the branch
at s=k+n and the test rem=0. The last continuation ignores the
second bit and uses fast h false. This establishes the indicator
kernels of the note with coincident destinations added.

Write A_b for Ordinary, B_b for Start and E for End summed over d.
By deckUnit, rollUnit and advanceUnit, L_b/L_(b+1) equals
den^q·8(16 radix)^(q+1). Hence α_b=L₁/L_b is integral.
Induction on b gives the row-vector identity

    M_(b+1) = Σ_{r=1}^b α_r P_(r−1) B_r A_(r+1) … A_b.

The new summand has empty product, all previous summands acquire
A_b by finite distributivity. Multiply at b=6 by E and add
α₇ P₆ Direct. Dividing by 2^192 L₁ restores precisely the seven
denominators. The weight calculation above gives W/V, proving
widthCost = W Z/(V·2^192·L₁).

## SignLogTopLoss

Use the canonical completion and the padded **distinct query**
placement of [SignLogTopLoss](SignLogTopLoss2752.md). No premise of
distinct oracle answers is needed. At tips nonces distinguish all
five occurrences. At a join newP can emit (x,y) only at half-step
2x if y<x, otherwise 2y+1, and at most once there. This is uniqueness,
not exhaustiveness. In [useB](../../src/Top2752Recovery.lean) the
lookup is in F. Each missing pair is appended once because the two
child lists filtered by loneB have no repeated indices by induction.
The recorded output indices are distinct since reading back the li,ri
fields recovers the distinct source pairs. Thus the full E list also
has no repeated index pair.

At a selected join occurrence both operands come from child loneB.
Each operand value occurs exactly once on its own side in the full
child E. Equality of its query with another occurrence's query forces
equality of the ordered operands (wireCircuit stores the two low
128-bit parts and the two remaining bits). It therefore forces the
same child indices and the same occurrence. This proves the selected
query class is a singleton even if two unselected occurrences alias.

Now invert each selected slot in [Draw.matchesKept](../../src/Uniform2752TopKey.lean)
to its unique occurrence. Any other occurrence on that side with equal
full value would have a different slot by the singleton property, but
the same projected low 120 bits by merkleNodeOf. This contradicts
cntU's Uniq on univ. Thus both inverse indices survive loneB. The
residue test is exactly [agree](../../src/Top2752Scan.lean), namely
low 120 bits followed by the scheduled modulus. The ordered indices
occur in the flatMap/filter of pairsB, and mapping back to their slots
is a left inverse. Consequently matchesKept ≤ length pairsB before
take. Extra dummy slots and cross-side ties can only remove counted
pairs. The inequality is pointwise, including on repeated-query tables.

## Smaller price checker

For row c start with only the first n=29−c entries. Emit the positive
part of the head, then replace the signed row by zipWith (λ a b ↦
b−256a) row row.tail until empty. After i iterations the list equals
the first n−i entries of RimBridge.power i on the full signed row.
The base case is take n. In the step every output j<n−i−1 uses only
inputs j and j+1, which are in the induction prefix. Apply RimBridge.step
at j. Thus no missing final neighbor is read. The positive part is
taken for emission only.

This needs Σ choose(n,2) = 2,036 differences across n=24…29.
Even trimming each independent power i to its first i+1 inputs would
need Σ choose(n+1,3) = 18,815 differences. In a Python integer trial
on the six installed rows, the median elapsed time per pass over five
batches of 50 passes was 0.53 ms shared versus 4.82 ms independent,
with equal outputs. The counts apply to the arithmetic recurrence.
Lean kernel performance remains unmeasured.

## Existing support results and budget effect

In the front argument alone one can weaken support to
∀ n j, n < j → x n 0 j = 0. No other s is read in the recurrence
at s=0. The common triangular hypothesis works for both sides.
It is exactly [WarmExtent2752.Fits false](../../src/WarmExtent2752.lean#L9)
at every degree. The same file's outside proves the result for raw.
[WarmShare2752.within](../../src/WarmShare2752.lean#L66) preserves
the invariant for any supported suffix, and
[WarmChain2752.supported](../../src/WarmChain2752.lean#L70)
gives it for every stack. The following specialization needs no new
support induction on the warm side.

```lean
open WarmChain2752 WarmCookFee2752 in
example (ss : List Slot) (small : ∀ s ∈ ss, s.root ≤ 512) :
    ∀ n, WarmExtent2752.Fits false n (schedule ss n) := by
  rw [schedule_eq ss small]
  exact supported ss
```

This is a proposed statement and proof, not a build result.
[WarmCookFee2752.first and last](../../src/WarmCookFee2752.lean)
already specialize schedule_eq to the front and rear lists.
Apply the same argument to any suffix by restricting small to its
members. These are theorems about WarmCook2752, so a direct proof
for the separate MenuDP.cook function still needs the support
induction above or a pointwise equality bridge.

The support restriction excludes no reachable row and the corrected
height-zero branch agrees with the evaluator. Changing the fuel
description does not change a single root value. Thus these corrections
add 0 µG and preserve the reported 1432−(1016.574+114.847) ≈ 300.58 µG
conditional room. This conclusion concerns the change in cost only.
