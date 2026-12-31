# Second pass on closure size and measured time

Baseline from [ReaderCostAudit2752](ReaderCostAudit2752.md) on 6da5f6be81.
Proposal only. No builds. The [counter](../../tools/reader_cost_remainder.py)
takes the same ranked TSV and excluded source directory, under Python
`-I -B`. Its stdout SHA-256 is
`547a8e1c7b947fe829b420026314aada1934aac11bd58aa50cba7b71fe581218`.
Counts refer to this inventory only.

| Family, most specific prefix first within overlaps | Remaining bytes | Timed / modules | Sum of best seconds |
| --- | ---: | ---: | ---: |
| PairedLowRun | 42,033,500 | 22 / 920 | 895.42 |
| RimArithmetic outside Fusion | 31,210,773 | 0 / 230 | — |
| PairedHigh | 19,946,342 | 0 / 368 | — |
| ChainCompact | 14,298,221 | 20 / 81 | 1,049.28 |
| PairedLow outside Run | 14,255,064 | 8 / 70 | 379.84 |
| RimArithmeticFusion | 11,353,819 | 0 / 541 | — |
| FinalPProductCell | 9,813,680 | 430 / 627 | 71,414.25 |
| Other FinalPProduct | 5,385,563 | 61 / 289 | 2,584.36 |
| ChainRadius | 1,369,337 | 184 / 284 | 5,415.07 |
| Uniform2754Load followed by digits | 887,283 | 106 / 106 | 33,890.90 |
| All families | 181,425,895 | 1,579 / 9,671 | 143,094.26 |

The table shows selected families and the total. The two largest timed
families account for 105,305.15 seconds. Missing times preclude a ranking
of the full closure. These are historical module measurements, including
overlapping work, with no timing attribution inside a module.

## Four disjoint substitutions

Count the exact change to source text using the indicated templates,
including the replacement definitions and holding all other text fixed.
These estimates exclude new helpers, imports, concrete parameter bindings,
checkpoint syntax and proof edits. They measure no change in compiled size
or time. Together they save 77,181,035 bytes, leaving 104,244,860 bytes.

1. **Run, 41,282,368 bytes.** For the 198 excluded Run modules keep
   source and raw verbatim and put the replacement after raw. Use the
   [T2 plan](../Uniform2754GatePlan.md) with the following exact choice
   data. Every one of 76,378 explicit columns fits 18 digits of 208 bits.
   In each group of three the zero flags coincide. Store a single bit at
   `6*((9*x+y)*9+z)+k` iff digit zero of that group is nonzero. The 198
   masks are distinct and contain 202,493 set bits in total. Use zero
   outside the 9×9×9×6 box, checking bounds before flattening.
   The template is `sheet := generate q mask raw`, offers and enormous
   its two projections. Pack raw false f k x y z plus one on selected
   rows, zero elsewhere. Pack raw true f k 0 0 0 directly for k≤q in
   enormous. In both use positions 3*k+f for f<3. Require each written
   digit below 2^208. Division by the positional weight and reduction
   modulo 2^208 then recover that digit. Keep digits, broadOK, all X
   tests against raw and the existing result and end bound. For actual
   staging use arrays from b=10 down through b=2 with the preceding
   checked result as input and the original function as fallback on
   uncached keys. A recursive call through memo at each lookup defeats
   compiled sharing. Pilot q=17 (stage) and q=28 (trimStage).
2. **High, 19,126,652 bytes.** Apply [S2](../Uniform2754GatePlan.md)
   to all 35 Data modules. The counted text replaces localWords through
   wideWord by one buildFast sheet and three projections, using list
   indexing with default zero. Bind u,b,q,D and next as in the individual
   stages, starting at fastFinish and sharing the b=2 output across the
   b=1 widths. Keep output and tails, replay the local, tail and broad
   checks and runHit. The producer is only a candidate. Pilot the full
   q=30 chain with both b=1 widths before scaling.
3. **Rim pairs, 16,016,231 bytes.** In DefShutTargetValues,
   DefShutSideValues, DefDoubleValues, DefOneValues, EndLagValues,
   DefCenter and EndLastValues there are 547 literal pairs with an
   immediately following kernel proof of equality to a named expression.
   Substitute precisely that expression, e.g. pairOne0 becomes onePair 0.
   Keep each _eq statement by reflexivity. For a shared evaluated
   checkpoint retain the original equality check instead. Pilot one
   whole bank including its first downstream numeric comparison. This
   detects expensive unfolding moved into the consumer.
4. **EndExact78, 755,784 bytes.** For each literal in row order set
   e=78−c−h and d=1020·32400². All 3,160 integers divide exactly by
   d^e, as checked by divmod. Substitute the quotient in hexadecimal
   times d^e in decimal whenever shorter. The identity follows from the
   zero remainders for this finite input. Keep candidate78Checked and
   candidate78_le. A cross inequality alone would not justify replacing
   a specific witness with an arbitrary rounded endpoint.

**Negative result.** Across all excluded ChainCompactStore files
(11,594,716 bytes), count all fields including padding in each literal
chunk. For 25,792 prototypes of 1029 bits there are 25,482 distinct
values. One global dictionary plus flat 15-bit indices costs 26,607,858
bits versus 26,539,968. For 380,416 tags of 53 bits there are 296,112
distinct values. With 19-bit indices the cost rises from 20,162,048 to
22,921,840 bits. Skip that encoding. No savings assumed for the high
profile envelope or the remaining Fusion proof text either.

## Product Cell certificates

Including numbered subdivisions, steps B, G, D, C, E, F, A respectively
have 14,509.25, 13,899.63, 9,401.08, 9,210.40, 9,183.62, 5,690.60 and
5,370.81 recorded seconds. G is covered by the first audit. For the rest
use [CellCommon](../../src/Uniform2752FinalPProductCellCommon.lean).
The following are counts of logical requests before internal sharing.

### Share metadata before changing any bank

For q≥9, capN=9, u in {16,32} and j≤10 prove pointwise in qr

    checkContractMeta q u 9 j S E qr =
      checkContractMeta 9 u' 9 j' S E qr

for arbitrary S,E. Representatives (u',j') are (16,0), (16,1),
(32,1), (16,2), (16,3), (16,8), (16,10). Only j=1 distinguishes
widths. Replace j=3..7 by 3 and j=8..9 by 8. Indeed min q 8 and
min q 9 are constants. The active core condition is identical throughout
3..9. The next supportedB for dates 4..10 has one predicate, and
shapeOf changes at 8. At j=10 both the active and successor tests
change. The edge list and shift test now agree definitionally.
Apply function extensionality and rewrite checkRange with the shared
stateBankCell and sharedEBank. This keeps every cMeta_ok statement
and reduces 407 checks of 6,006 positions to seven, or 2,444,442
positions to 42,042. Pilot this separately since it changes no data.

### Sparse contract and shift reuse

The dense trees have 4,243,456 leaves. Enumerating activeContractCoreB
gives 8, 640, 3028, seven times 2532, then 4185 cores per cell in
date order. This uses all tuples of sum at most nine except k=9 and
all three roles. The omitted tuple fails the k bound. There are
946,645 active cores across 37 cells. At j=3 the mask is 15 for 33
cells and 7 for four. Including shifts gives 1,217,569 active leaves.

Use a sorted vector of active indices, with a checked map from each
active index to its slot. Prove coverage by rank inversion and the
active predicate on the enumerated tuples. Check the index and pair
at every required slot. Return zero on inactive indices as contractLeaf
does. The precise replacement for the bank equality premise is

    ∀ i < 2 ^ contractDepth 9 j, get i =
      contractLeaf q u 9 mask j S E panelOnes panelMask next i.

Generalize termsAccFast_eq_termsAcc by induction over the terms using
this lookup law at the bounded index from checkTermFastOk. Transport
the resulting equality through stepAccFast as in checkStepFast_to_checkStep.
Keep checkStepAt and receiptOfCellChecks unchanged. Literal PairBank
equality need not hold for different representations.

For StepB compute one 51-field edgesAcc per active j=3 core, shift
zero, ones and mask extended to 51 fields. Write the result (T,Y),
B=2^144. For each allowed shift s the old result is exactly

    (T, (Y / B^s) % B^48)

provided T<B and the next bank passes well-formedness on the supported
successors. Otherwise use the original evaluation. To prove this,
expand shiftsAcc and edgesAcc by list induction. Each lane l receives
the sum of flat weights times next tops plus shift weights times next
fields at p.1+l. The metadata gives p.1<20 and successor support, so
even l=50 reads at most field 69. Padding and monotonicity bound every
field by its top. Nonnegative weights then bound every lane sum by T.
Hence no carries and selecting the window commutes with addition.
The scalar ignores s. This can remove 270,924 repeated edge traversals
if the bound always passes. Count exceptions in a pilot before claiming
a saving. Use next-bank well-formedness independently of the step proof.

### Batch the 20,255,280 final field comparisons

For checkStepFast let X be the low 48 fields of ap.2, Y the 48 fields
of tp.2 starting at 4, rebased and multiplied by 2^68. Require the
unscaled fields below 2^76 to avoid carry, falling back otherwise.
Set H to the repeated high bit in 48 fields. Split X and Y into high
masks Xh,Yh and low remainders Xl,Yl by masking and subtraction.
The exact test X≤Y lane by lane is

    L = (H + Yl − Xl) AND H
    ((Yh AND (H XOR Xh)) OR ((H XOR (Xh XOR Yh)) AND L)) = H.

Every lane of the subtraction lies in [1,B−1]. Its high bit detects
the low comparison. Unequal high bits decide the answer directly.
Keep wtOk, the scalar bound and scalar comparison unchanged. Prove
the new check implies the old one for each rank before lifting to
checkRange. Pilot B1 and B2 together so construction and checking
are both charged.

## Load certificates

The 70 ordinary Stage modules plus eight split children have 26,172.79
seconds, versus 4,729.23 in the seven A modules. Target the checked
uncached recurrence too. Restrict the following to u=16, q=16..21,
j=1..10 and Suggest.keys j at limit 10. Retain the old evaluator for
other keys. Stage d+1 uses j=10−d.

In [Recover.fastStep](../../src/Uniform2754Recover.lean) set t=k+a+c.
Since k+x+y+z≤10 and a+c≤6 we have q−t−x≥y and n+z≥6.
Thus rem=y and the local tz=min ty rem is ty. All loop coefficients
are positive since the n+z factors alone can supply the requested
a+c letters. At j=1 only a=0 occurs, otherwise the full degree-six
triangle occurs. No visited pair is blocked.

On the branch t+x+y<11 precompute the unscaled part of
[edge](../../src/Alias29IntegerStep.lean) by (q,j,k,x,y,tx,ty,a,c,i)
within fixed U,F. Indeed every lookup is F(tagKey i (t−i) x y h tx ty).
The row, mass, scalar, excess, padded words and lane products are all
independent of z,tz. Keep the incoming multiplier
m=ceil(p·S/(D^(a+c)·divisor)) per request. Factor it out only from
ordinary products. In particular retain ceil(m·M·(other%B)/2) and
ceil(m/2) separately. Recover.groupDebt calls edge with max 8 j, so
the short branch tests only C=0 and the other lookup tests j<10. On the tail
branch cache plainTail by k,a,c within the stage. Keep all ceilings
inside their original sums. Counting i=0..t gives 20,064,600 non-tail
requests for 2,236,248 distinct unscaled records. Chunk by k to limit
memory and measure whether lookup overhead pays off.

Prove the reconstructed Triple equal to edge by branch splitting and
associativity, then lift through total3 by induction. A checked cache
must give the stated record at every hit and compute directly on a
miss. Combine with the bounded poly lemma from the first audit. For
rare and broad use the separate full-degree identity

    coef (pair 1 ^ N) a c = choose N c * choose (N−c) a

for N=q−k≤21 and a+c≤N. Expand (1+R+R^29)^N by choosing the c
high positions then the a ordinary ones. No two exponent pairs alias
since N<29 and no coefficient carries since 3^21<R. Keep rare's
degree cutoff and broad's full sum. Preserve Tree.test against the
original a and b functions by rewriting with the proved equalities,
including the fallback in Tree.read. Keep phaseNext, finishAt and
sizeAll. Pilot Load21Stage1 and its four children followed by Join
and Sizes. No kernel speedup is inferred from request counts alone.
