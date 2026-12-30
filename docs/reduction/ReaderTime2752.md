# Checking Product and Load with fewer repeated operations

Source 858d480dc0. Proposals only, no builds. The read-only
[counter](../../tools/reader_time.py) takes the same ranked TSV as
[the remainder audit](ReaderCostRemainder2752.md) under Python `-I -B`.
Its stdout SHA-256 is
`fbb052405a88ee118cc69ee02f4be0c61bff2f7d147438e6edc778bb7661f9ea`.
All counts are logical demands in one pass. They do not model kernel
sharing, proof checking overhead or the cost of multiplying wider words.
The first two families together account for 105,305.15 of 143,094.26
recorded seconds.

## ProductCell, 71,414.25 s on 430 of 627 modules

### Certify only the contracts actually read

Use [CellCommon](../../src/Uniform2752FinalPProductCellCommon.lean)
and the 37 cells with StepG at cap 9. Parse sharedRawRankGroup in
[EBankDefs](../../src/Uniform2752FinalPProductEBankDefs.lean), counting
bits 9..28 per edge. For each supported row follow rawOffers including
the actual quota, skipping zero numerators. At j=0 only t=0 survives
since w=0 and aNum=0. Later all selection coefficients are positive
by induction on the linear factors. A special t=1,l=0 term contributes
role 0 iff n>w and role 1 iff w>0. For each other retained term use
role 2 iff l=1, else 0. Keep both chord endpoints precisely for
3≤j≤9 and 0<rem<maxW. Apply every nonzero mix shift. These tests
determine addresses without evaluating rad or the weight magnitudes.

| Per pass over all cells | Contracts | Edge visits | Shift terms |
| --- | ---: | ---: | ---: |
| All active leaves | 1,217,569 | 13,902,216 | 101,409,860 |
| Union of actual reads, including shift | 943,863 | 10,113,404 | 73,310,056 |
| Union by core, sharing shift windows | 810,226 | 8,688,636 | 62,970,699 |

These counts exclude the inactive dense leaves. There are 5,093,264
term occurrences. A checked partial map suffices. Use a slot vector
of (address,answer) and a directory from the old address to a slot.
For each occupied slot require that answer equals contractLeaf at its
own address. For each term keep checkTermFastOk and check that the
slot exists and its address equals contractIdx. The precise implication
needed in termsAccFast_eq_termsAcc is

    ∀ tm ∈ ro.2, get (addr tm) = contractLeaf … (addr tm).

It follows by rewriting along the checked address, without any
uniqueness or off-domain premise. List induction now gives equality
of the two accumulators. Use the existing metadata and rank hypotheses
and preserve the checkStepAt conclusion. The full lookup law in the
previous note is sufficient but stronger than needed. Cache rawOffers
at (q,u,j,k,x+y,h,w) with rad and quota fixed. The definitions only
inspect x,y through their sum in n and maxW and through x+y in pay.
This takes 421,985 supported rows to 136,271 offers lists. Continue
using the real x,y in the contract addresses.

### One convolution per nonempty edge shift list

Set B=2^144. For an edge e with successor pair (T,P) define

    W(e) = ∑ (r,w) in e.shifts, w B^(19−r)
    Q(e) = ((P mod B^72) W(e) / B^19) mod B^51.

Certify W alongside the 5,138 shared edges by equality to this fold.
Check the scalar sum A of all (flatW+sum of shift weights)·T for the
core before using the formula. Require A<B. The checked metadata
gives r<20 and successor support. Well-formedness at the next date
bounds every digit of P mod B^72 by T. At *every* degree of the
product, including the discarded low degrees, the coefficient is at
most T times the sum of shift weights, hence ≤A. Therefore no carry
occurs. At degree 19+i for 0≤i<51 the coefficient is precisely
∑ w·field(P,i+r). The largest read is 69. Add Q over edges and add
the sum of flatW·T times rep144 51. The same bound proves no carry
in that sum. Extract digits s..s+47 for shift s≤3 and return scalar A.
This is edgesAcc by its two list recursions. A scalar failure can
fall back to the old computation. For a used core a positive integer
weight and ap.1<B already imply A<B, since the term contributes
weight·A to ap.1, a sum of naturals.

The 62,970,699 shift products become 6,030,556 wider products skipping
empty lists. Keeping lists of length under four scalar gives 6,088,371
products of mixed widths. The broad product can be more expensive
than a handful of scalar multiplies. Pilot the checked directory first,
then vary the cutoff on q=12 StepB1 through B2. Time the cell Defs as
well, since buildStepBankFast independently builds a contract bank.

### Fuse StepG with rounding

For j≤10 check exact equality of the current pair to the output of
buildStepBankFast's rounding expression applied to the checked ap.
Require ap.1+2^68−1<B, otherwise retain the old tests. Starting with
well-formed date 11, prove simultaneously by descending date that each
supported row is well formed and passes checkStepAt. Each term panel
is monotone and bounded by its scalar by the successor padding and
nonnegative weights. Thus the same holds after summing and adding the
constant drop. No lane reaches B even after adding 2^68−1. The packed
round and outPanelMask give the exact coordinate ceilings divided by
2^68, each fitting 76 bits. Ceilings preserve monotonicity and the
scalar bound. padPanel establishes both end ranges directly. Each old
step inequality follows by multiplying a ceiling by its denominator.
This replaces 421,985 separate well-formedness rows and 20,255,280
step field inequalities by 421,985 pair equalities and scalar guards
when they pass. It subsumes the comparator proposal for these rows.
Keep the old guard checks at 11, wf_ok_all, receiptOfCellChecks and
all public receipt statements. Check that no lower-date step proof
is used to establish the successor hypothesis.

## Load, 33,890.90 s on all 106 modules

Stages 1..3 including children cost 9,876.08 s, 4..9 cost 15,924.04 s
and 10 costs 372.67 s. The seven A modules cost 4,729.23 s. Use
[Recover.groupDebt](../../src/Uniform2754Recover.lean). It passes
max 8 j to [edge](../../src/Alias29IntegerStep.lean) while keeping
shape j and start u j. Thus C=0 is the only short-branch test after
the scalar cases. For the other lookup the test remains j<10.
This distinction from the legacy recurrence matters below.

### Reuse the three common dates

For q=15..21 the old Alias29Check modules are already in this closure.
At depth d=1..3 transport their C1,C2,C3 by
[Recover.lastThree](../../src/Uniform2754Suffix.lean). Given the
current proof A_d for a_d this gives a_d = legacy.c_d. On each
old tree hit compare the proposed leaf to the old read value.
Prove the old value is the one returned by c_d by following Tree.read
and checking the stored key, with the old fallback left intact.
On misses evaluate a_d as before. A convenient certificate is a
parallel traversal of the new tree with a flag selecting either
this lookup equality or the old leaf check. Split induction and
Tree.join give Tree.test a_d t_d. No equality of tree shapes is needed.

Legacy keys at j=10,9,8 number 2,926, 1,716 and 1,001 per load.
In the new keys restrict tz=0, ty=0 except at 10 and tx=0 at 8.
These are exactly the old loops and the mixed radix keys are injective
on these ranges. Thus 39,501 of 104,181 checks on those three dates
can use reads instead of recurrence calls. There are 284,900 keys
across ten dates. Do not reuse d=4 by this argument. Pilot one split
Load21Stage1 child and verify both old and new modules remain acyclic.

### A record for an entire group

Independently count all seven loads before any common-date savings.
The non-tail branch t+x+rem<11 implies rem=y since q≥15 (if y were
clipped, t+x+rem≥q). Conversely t+x+y<11 gives n+z≥5+a+c and
q−k−x−c≥a. Thus each counted pair occurs with positive coefficient,
including q=15. Do not extend the same simplification to the tail.
The old 23,408,700 edge requests in 4,231,248 groups need 2,608,956
unscaled edges in 488,432 records keyed by (q,j,k,x,y,tx,ty,a,c)
at fixed U,F. The number entering the nonscalar branch drops from
8,195,425 to 1,029,441. Construct one record on first demand, indexed
by the prefix with z,tz removed. Split the checker by prefix so that
one proof checks every z,tz at this prefix. Keep t+1 terms inside
the record builder, then use constant-size reconstruction per group.

Let m be the incoming multiplier, S=2^192. For each i write the flat
numerator as m·D_i (scalar or excess times val). Write zero as
m·Z_i+ceil(m·H_i/2) and many as m·L_i+ceil(m/2)·J_i.
Missing terms are zero. For C≠0 the four coefficients are
(G−M)·val, M·(other%B), lane n A v and lane (n+1) C (padded other).
For C=0 take G·val, 0, lane (n+1) (A·B+C) v and 0.
Here B is the Integer radix. Store sums D,Z,H,L,J and the number O
of odd H_i. The exact totals for zero and many are

    m·Z + (m·H + (m mod 2)·O)/2
    m·L + ceil(m/2)·J.

Indeed twice each ceiling equals the numerator plus its parity.
For flat use R=S² and store

    V = ∑ ((−D_i) mod S) R^i
    Msk = ∑ (S−1) R^i
    E = (((m mod S)·V) AND Msk) mod (R−1)
    flat = (m·D + E)/S.

Use the least nonnegative residue, implemented by (S−D_i%S)%S.
Each product digit is below R. Masking extracts the individual
corrections to round upward. Their sum is at most 11(S−1)<R−1,
so the final reduction sums them exactly since R≡1. This retains
every individual ceiling. It changes 23,408,700 flat ceiling
operations to 4,231,248 reconstructions including one packed
multiplication and modular sum each. Benchmark the simple scalar
version for short groups. The masks depend only on t.

Prove the record invariant by total3 induction and the two arithmetic
identities, checking any staged record once against its inputs.
Use the reconstructed Triple inside fastStep, leaving rare, the tail,
finish, uncached, Tree.test, phaseNext, result and sizeAll as original
specifications. A candidate acceleration alone does not discharge the
checked equality. Pilot Stage4 first to separate this from reuse.

## Untimed inventory and sensitivity

| Family | Untimed | Timed |
| --- | ---: | ---: |
| PairedLowRun | 898 | 22 |
| Ordinary | 670 | 0 |
| RimArithmeticFusion | 541 | 0 |
| SmallPanelProd | 420 | 0 |
| PairedHigh | 368 | 0 |
| High | 305 | 0 |
| ContactsPair | 283 | 0 |
| Transport | 240 | 177 |
| RimArithmetic outside Fusion | 230 | 0 |
| FinalPProduct outside Cell | 228 | 61 |
| Check | 221 | 0 |
| ChainBins | 209 | 36 |
| FinalPProductCell | 197 | 430 |
| Remaining | 3,282 | see counter |

After stripping the project prefix use named families then the first
capitalized word. The counter reports every group with at least 30
missing times. For 2,490 missing modules with at least ten timed peers,
imputing each family's nearest-rank quartiles gives totals of 66,409.64,
127,914.62 and 162,942.14 seconds. For the other 5,602 modules use
the pooled 21.25, 50.59 and 97.77 s as scenarios only. Combined these
give about 52, 114 and 197 additional serial hours. This is a sensitivity
calculation with severe selection bias, not a confidence interval.
In particular the small files can contain huge kernel checks.

A cheap structural pilot is the 654 untimed Run X siblings with exactly
one import of their own stage. Batch up to three within each of 198
parents. This leaves 290 modules, saving 364 module starts. Preserve
each original part theorem and namespace, retarget consumers, check
peak memory and parallelism first. No arithmetic check disappears.
For a separate arithmetic pilot, derive coherentCheck from the mask
generator and its per-digit fit checks in the remainder note. The
198 parents otherwise scan 866,052 row positions for coherence.
Retain the X and wide tests. Do not classify the 420 SmallPanelProd
files as cheap from their byte counts. Daily.stripe can invoke a full
batch with two charges per h. Sample one deep page, one Run family,
one Ordinary chain and one Fusion tree before relying on the estimates.
