# Untimed closure and additional certificate pilots

Source 1e905fbe4. Use the TSV and excluded-src identified in
[CostTasks](CostTasks2752.md). Run the [counter](../../tools/reader_untimed.py)
on this baseline before changing a file.

```sh
python3 -I -B tools/reader_untimed.py "$TSV" "$EXCLUDED"
python3 -I -B tools/reader_untimed.py "$TSV" "$EXCLUDED" --modules --pairs
```

The first stdout SHA-256 is
`1ac91f8050dc8e89985855691d5bd941b84e93184fb406e15c961dabc5fe7a43`.
The second adds 8,092 individual family assignments and 752 proposed
file pairs. Keep the listing private. The counter checks source byte
lengths and walks textual import headers from the lakefile root
Uniform2752FinalPProductRankSlicesAll. It reaches exactly the 9,671
listed modules. Of these, 1,579 have recorded times. The others contain
518,448,396 source bytes including 1,022 excluded modules.

The family rule matches ReaderTime, stripping Uniform2752, Uniform2754
or Alias29 and taking the first named prefix, then falling back to the
initial word. It gives 405 buckets. Marked counts files containing
`decide +kernel` or `eval%` after simple comment removal. K and E
count occurrences, including multiple per file. These are textual
indicators. They do not measure reduction time.

| Family with ≥190 missing times | Missing | Marked | K | E | Cards |
| --- | ---: | ---: | ---: | ---: | --- |
| PairedLowRun | 898 | 884 | 1,116 | 0 | B2, B3 |
| Ordinary | 670 | 27 | 94 | 0 | U1 |
| RimArithmeticFusion | 541 | 530 | 15,457 | 0 | F1, F2 |
| SmallPanelProd | 420 | 420 | 16,100 | 0 | U2 |
| PairedHigh | 368 | 292 | 1,311 | 0 | B4 |
| High | 305 | 28 | 47 | 0 | U1 |
| ContactsPair | 283 | 59 | 772 | 0 | U1, U3 |
| Transport | 240 | 11 | 13 | 0 | U1 |
| RimArithmetic outside Fusion | 230 | 131 | 5,175 | 0 | F3, F4 |
| FinalPProduct outside Cell | 228 | 171 | 1,950 | 451 | U6 |
| Check | 221 | 206 | 3,811 | 0 | U5 |
| ChainBins | 209 | 191 | 3,449 | 3,429 | U4 |
| FinalPProductCell | 197 | 179 | 18,500 | 509 | P1–P6 |
| **All families** | **8,092** | **4,285** | **77,284** | **6,997** | |

B, F and P refer to the exact files, target manifests, staging and
unchanged statements in [CostTasks](CostTasks2752.md). Apply those
cards once, with no second credit here. In particular 654 missing-time
X modules are eligible for B3. F2's sums and U2's pages are high
priority to sample alongside a timed ProductCell analogue. The 3,807
unmarked files need their own sample. The earlier 52/114/197 hour
scenarios are especially sensitive to the unmeasured difference between
these populations. Never multiply K or E by the pooled median.

## Common checks

Each U card uses the two commands above and the tracked-only submission
and axiom protocol in CostTasks. For these additional cards set MODULES
from the literal array under Check instead of cost_targets.py. Expand
U to Uniform2754 and P to Uniform2752FinalPProduct in the prose only.
Add new tracked modules to lakefile.toml globs. Keep all old theorem
names and public statements verbatim. Counts below are per full pass
before any implicit sharing. Compare queue seconds and peak memory for
the entire pilot including the consumer before scaling.

## U1 · Combine adjacent proof modules

**Depends** on none. **Files** the two names on each join line.
Pilot UOrdinaryDiscountAverage → UOrdinaryExpansion, UHighSourceAge →
UHighSourceFees and UTransportBottomDriverChannelBound →
UTransportBottomDriverCoin. **Replace** two compilations in the
closure by one. A and B must be untimed tracked files of at most 8192
bytes each, unmarked, same family, B importing A alone and A having
only B as a direct consumer in this closure. Use the emitted disjoint
pairs. In B replace its import of A by A's imports. Put A's body
inside a fresh anonymous section ending before B's original body.
Keep namespace endings, scope openings, attributes and options local
as in the originals. Leave A as a compatibility import of B outside
the measured closure. Do not apply to modules with initialization,
module-sensitive declarations or an unclosed section. Check for cycles
and declaration collisions in the queue before expanding.

**Keep** both original sets of declaration types, in particular

    expandedNN (lo : ∀ V, 0 ≤ F V) (n h : ℕ) (S : Finset H)
      (k : ℕ) (V : Finset H) : 0 ≤ expanded rule A F n h S k V
    ageFees ... : let raw := 2^(11-(t-r+j))
      (raw ≤ baseFee t r * priorFee d ∨ (r=t ∧ d=1 ∧ j=9 ∧ raw=4 ∧ baseFee t r=2)) ∧
      (d.natAbs>2 → raw ≤ outerFee t r) ∧ (d.natAbs=2 → raw ≤ aliasFee t r)
    coin_positive (price : CoinRates m pos sk policy fuel again fs f cap) (T : Table) :
      (∑ U ∈ positive m pos sk policy T fuel, f U) ≤
        cap * (positive m pos sk policy T fuel).card

Use the original ageFees binders and proof unchanged.
**Check** the compatibility files separately so they are outside
the timed path.

```sh
MODULES=(Uniform2754OrdinaryExpansion Uniform2754OrdinaryOpenPrice
 Uniform2754OrdinaryHistoryDrawOpen Uniform2754HighSourceFees Uniform2754HighSourceFrame
 Uniform2754TransportBottomDriverCoin Uniform2754TransportBottomDriverReplay)
```

Up to 252 starts in Ordinary, 100 in High, 72 in Transport and 43 in
ContactsPair, 752 across all buckets. No claimed arithmetic reduction.
This only saves starts when building the measured root.

## U2 · Group the two Daily charges

**Depends** on none. **Files** new USmallPanelGrouped importing
UChainCompactFullDaily, USmallPanelProd27_64_4, then
USmallPanelProd10_16_10 using USmallPanelFinalBand. **Replace** the
varying term of Daily.charge by a sum indexed by l,t. Keep the two
quickCode gates and skip the high endpoint at span zero. Preserve
the original engine at each state, including EndFast.compute for the
20 final pages. For c=ChainDetailed.rates, cap=min 4 (8−k), define

    C(l,t,w) = choose c.h l *
      ∑ a=0..min w t, choose w a * 2^a * choose (c.n−w) (t−a) *
                       c.p^(t−a) * c.d^(c.N−(t−a)).

For l≤min c.h cap and t≤cap−l use scale C(l,t,w) on
detail v q u b s l t. Cache this detail once per (l,t) across the
two endpoints. Skip t>Page.cap q−k−x−y−h and nonzero t when b=0,
since detailed is then false and flat 0 has both components zero.
Within each endpoint require t≤c.n. Prove the grouped price equals
`weigh c w cap (fun l t => detail v q u b s l t)` for w≤c.n,
k+x+y+h≤Page.cap q. Expand both Price projections. The inverse
to (a,b')↦(a+b',a) is (t,a)↦(a,t−a). The omitted upper limit
t−a≤c.n−w contributes zero by choose_eq_zero_of_lt. Distribute scale
over the sums and use canon_eq. Leave fixed, boostBill, first, target
and ok unchanged. Prove the grouped batch equals Daily.batch, and
the analogous final batch equals EndFast.caseAt. Lift both by funext
through upto. On failed bounds use the original batch.

**Keep** `donePage : Daily.page 27 64 4 = true`,
`paidPage : page 27 64 4 = true` and `paidPage : page 10 16 10 = true`.
Rewrite terminal stripe, line and finalBand proofs, keeping interval
assembly. **Check**

```sh
MODULES=(Uniform2754SmallPanelGrouped Uniform2754SmallPanelProd27_64_4
 Uniform2754SmallPanelLoad27 Uniform2754SmallPanelProd10_16_10 Uniform2754SmallPanelLoad10)
```

The counter reads the 53-bit tags using starts, rank, Page.address
and the two endpoints. Of 346,680 code tests, 311,920 are present.
3,872,909 coefficient terms contain 2,632,204 live detail occurrences,
1,869,680 distinct within endpoints and 1,131,200 across endpoint pairs.
The proposed saving is 1,501,004 live detail requests. Both charge
inequalities remain necessary when both endpoints are present.

## U3 · Discharge forced Gather tags once

**Depends** on none. **Files** Alias29ContactsPairGatherCell and
Alias29ContactsPairGatherPool23, later all GatherPool files including
excluded inputs via the primary staging protocol. **Replace** the first
two tag checks on i=true by

    theorem forced (u b e l : Nat) (o : Bool) :
      get u b e l true o 0 = 0 ∧ get u b e l true o 1 = 0

Unfold get, matrix, quoted. Since i=true each quoted branch returns
zero unless tag=2. Prove by simplification without unfolding gathered.
Rewrite the two zero packet components by rfl and keep the old kernel
comparison for tag 2. **Keep** `packet230_10_ok : agrees 32 1 3 0 true false packet230_10`
and `block2_ok (e l : Nat) (h : e+l≤6) (i o : Bool) : agrees 32 1 e l i o (block2 e l i o)`.
**Check**

```sh
MODULES=(Alias29ContactsPairGatherCell Alias29ContactsPairGatherPool23 Alias29ContactsPairGatherIndex2)
```

672 of 2,016 component equalities are forced. All 672 literal zeros
are checked by the counter. This is a small pilot since the discarded
branches already short-circuit. Do not infer the same rule for the
426 all-zero trios.

## U4 · Share sparse inputs across row indices

**Depends** on none. **Files** new UChainBinsInputs importing
UChainBinsSparse, UChainBinsB5N2X7 and USmallUpper340. **Replace**
repeated computation of the last four arguments of sparseCore by
one checked table per (u,b,x). Store, in lexicographic (y,z,w)
order over [0,Paths.cap b+2), the tuple

    (allTimes b x y z w, byTime b x y z w,
     rolled u b x y z w .center, rolled u b x y z w .free).

Check the length and every tuple by equality to the displayed expression,
one y-slice per proof. Use index (y*L+z)*L+w, L=Paths.cap b+2.
On a miss compute the original tuple. Prove lookup equals the tuple
for all y,z,w by the checked slice and the fallback. Substitution gives
`cachedFused u b k t l r x y z w = sparseFused u b k t l r x y z w`
by unfolding sparseFused. Lift by congruence through row, chunk and
Upper.page. Reuse the same checked table in all n or m at fixed
(u,b,x) via a companion module, never import a consumer from its
producer. Keep the original eval candidates in the first pilot.

**Keep** `b5n2x7y0z0Eq : chunk 16 8 2 7 0 0 5 = b5n2x7y0z0`,
`b5n2Pass : passes 5 2`, `p3400 : page 3 4 0 0 = v3400` and
`w34 : whole 3 4 = goal 3 4`. **Check**

```sh
MODULES=(Uniform2754ChainBinsInputs Uniform2754ChainBinsB5N2X7
 Uniform2754ChainBinsB5N2 Uniform2754SmallUpper340 Uniform2754SmallUpperBlock34)
```

In 3,258 hintChunk slices there are 2,301,979 slot positions and
16,561 input tuples by key. In 1,041 hintUpper pages there are
489,129 positions and 18,849 keys. These count structurally repeated
arguments, including lazy branches. Measure storage and lookup cost
before moving beyond one x. The k,t,l,r products remain per slot.

## U5 · Legacy group records

**Depends** on the arithmetic of L4 in CostTasks. **Files** new
Alias29LegacyRecord importing Alias29AdjustedTree, Alias29Check28D.
**Replace** the non-tail sum for u=16, q=16..28 by L4's record on
the legacy Alias29Host.keys. Preserve the actual j in edge, including
the C=0 **or j<8** short branch. In that branch set H_i=J_i=0,
Z_i=G·val and L_i=lane (n+1) (A·B+C) v. Do not import Recover.
At these q the same bound q−k−x−y≥6 makes rem=y, min ty rem=ty.
Use L4's exact total3 equality with j replacing max 8 j. Within each
stage partition by k as in L4, check every unscaled component and
lift through the terminal subtree tests. Keep scalar-only and tail
branches. **Keep** `q4 : Tree.test a4 t4 = true` in Alias29Check28D
and all result and sizeAll statements. **Check**

```sh
MODULES=(Alias29LegacyRecord Alias29Check28D Alias29Check28E Alias29Check28G Alias29Check28I Alias29Bundle27to28)
```

The old key loop has tz=0, ty variable only for j≥10 and tx variable
only for 9,10. Across 143,000 keys there are 11,873,940 non-tail
edge requests versus 2,267,174 unscaled edges in 408,954 records.
This counts legacy tests separately from the Load reuse pilot.

## U6 · Share the finished rank slice

**Depends** on none. **Files** PRankCertK_1_4 and then the 21
RankCertK slice modules. **Replace** repeated finishD projections by
one evaluated candidate D per slice with a kernel equality, e.g.

    finished_eq : D = finishD 4 0 (SK_1_4.getD 7 default).1

Rewrite the two arguments of each grpK proof by this equality before
kernel evaluation. Retain the two coefficient bounds, storeOk and
the original checkFromStoreK_sound. **Keep**
`accK_1_4 : checkFromAcc 1 4 0 4 (finishD 4 0 (SK_1_4.getD 7 default).1) = true`
and `sliceK_1_4 : checkShapeSlice 1 4 0 4 = true`. **Check**

```sh
MODULES=(Uniform2752FinalPProductRankCertK_1_4 Uniform2752FinalPProductRankSlicesAll)
```

253 group declarations each mention two projections. Target one
checked finish per slice instead of up to 253 group-local reductions.
The first projection itself is cheap. Drop this pilot if staging and
checking the full list costs more than the repeated reductions.
