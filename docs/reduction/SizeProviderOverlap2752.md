# Shared sources after RS-10b and RS-27

## Approach

The combined plan on #629 separates five providers. A single sum
of their individual source counts misses modules consumed through
several providers, while a simultaneous cut can count modules still
needed to state or apply the replacements. Compare the optimistic
cut with explicit imports retained for the proposed proofs.

## Estimate

Run `python3 -IB docs/reduction/scripts/size_provider_overlap_2752.py`
at source pin fd9c27ff721fab7e5b86e1c5c6ff03b93525a128. It reads
both Uniform2752CertificateReduced and Images2752, then applies
tools/decl_shake.py once at the four venue declarations. The tool
matches the blob at 17953096b66545ace60eec520c5f2be8699db627.
All module and byte counts below are measured by this replay.
R4 means UTF-8 bytes retained by declaration shaking at the baseline,
assigned to original modules. An absent file counts as zero.
This deliberately does not predict further changes to the shake,
identifier lengths, compression or pack layout.

Raw and R4 route sizes below are gross candidate pools. Replacing
proofs would require new source and evidence for the same boundary
inequalities. No additional μG, packed bytes or kernel speedup are
credited. In particular, the two-root closure has zero modules
starting with Uniform2752InteriorBandSieve followed by ColData,
ColGroups, SetsData or ShortData. Thus neither RS-43 nor RS-44 can
save bytes on this graph. BinsData is a different family, with 47 reachable modules.
The Uniform2752LowTables, Uniform2752TopTables and
Uniform2752ChildRepairTree prefixes are likewise absent. A saving
under CertificateWithWalk need not apply to CertificateReduced.
The 25 InteriorBandTicks_q modules are present and contribute
805395 raw and 763055 R4 bytes.

## Worked graph calculation

H removes incoming imports to Uniform2752HeavyInputs2752, L to
Uniform2752LatePort and B to SourceLowBridge2752 plus
SourceLowLoad06_2752, SourceLowLoad10_2752 and SourceLowLoad20_2752.
K removes incoming imports to Uniform2752FinalPProductRankSlicesAll,
C to Uniform2752FinalPProductScalarAllV2. Retaining another module
still permits replacements of these five providers beneath it.

Enumerate all 31 nonempty subsets in increasing cardinality. For
each, take modules unreachable from both roots, subtract the union
already attributed to proper subsets, and keep nonempty results.
Each module lost under the full cut occurs at least once by choosing
an inclusion-minimal disabling subset. A graph in general might
allow two incomparable minimal subsets for one module. The replay
checks that the counts sum to the size of the full cut here, ruling
out any such double counting on this graph.

| Cut | Modules | Raw B | R4 B |
|---|---:|---:|---:|
| H | 1180 | 4878835 | 4172937 |
| L | 967 | 7862403 | 7153505 |
| B | 1016 | 2468768 | 2165541 |
| K | 261 | 1948354 | 1827465 |
| C | 547 | 2475058 | 2303785 |
| H+L | 336 | 1477925 | 1177647 |
| L+B | 53 | 155228 | 141506 |
| K+C | 55 | 443861 | 366745 |
| H+L+B | 277 | 913016 | 725311 |
| All disjoint contributions | 4692 | 22623448 | 20034442 |
| Full baseline | 15504 | 67484617 | 57707489 |

The H+L, L+B and H+L+B rows
are the shared pool. They require the listed providers to change
together. The independent K+C interaction is separate.

## What has to stay

For each scenario add the named modules to the roots, still blocking
the incoming imports above. The next table measures what can still
disappear under the five-way cut. The last columns restrict that
count to the shared H/L/B pool.

| Imports retained | Modules lost | Raw B lost | R4 B lost | Shared raw B lost | Shared R4 B lost |
|---|---:|---:|---:|---:|---:|
| None extra | 4692 | 22623448 | 20034442 | 2546169 | 2044464 |
| Pooled | 4011 | 19996967 | 17912578 | 168437 | 143582 |
| SatDirect | 3899 | 19650618 | 17612691 | 164513 | 142040 |
| Low | 3752 | 18428961 | 16427304 | 164513 | 142040 |
| Low and Narrow | 3556 | 16466925 | 14652236 | 164513 | 142040 |

Pooled denotes Uniform2754ChainLateProofDpPooledCore, SatDirect
denotes Uniform2754ChainLateProofSatDirect, Low denotes
Uniform2752LateDirectLow, and Narrow denotes
Uniform2752SecurityInputsNarrow.

The existing low proofs import Uniform2752LateDirectLow through
Uniform2752LateDirectLow345 and Uniform2752LateDirectLow6. Keeping
both wrappers together with Narrow reduces the candidate pool to
3553 modules, 16448279 raw B and 14633632 R4 B. The separate LateDirectChecked-only cut exposes
139 modules, 1986099 raw B and 1981572 R4 B. It lies inside L and must not be added again.

## Can a smaller pooled interface recover the shared pool?

Pooled combines the direct, projected and incomplete charges via
PooledRows.combined, splitCell and small. Its import of
Uniform2754ChainPrefixProofPooledCore brings in
Uniform2754ChainPrefixProofFinalCost. The latter imports both
OrderedProofNativeProviders and PrefixProofReduced in the same
Uniform2754Chain family. Try replacing the FinalCost import at
PrefixProofPooledCore by Uniform2754ChainLateProofSplit.
This supplies splitCell and imports LateProofCell for small, cell
and the edge price. PooledRows.combined unfolds Edge.late and
reindexes the sum. Its displayed proof makes no call to the priced
page theorem in FinalCost. Elaboration under this smaller import
is an open check.

Holding the five provider cuts fixed, the Pooled import brings back
681 modules and 2121864 R4 bytes before the hypothetical edit.
Afterwards it brings back eight modules and 13997 R4 bytes.
Applied alone on the current graph the edit eliminates zero
modules. SatDirect restores 793 modules and 2421751 R4 bytes
both ways, and Low restores 940 modules and 3607138 R4 bytes
both ways.

Even a checker replacing all numerical Late tables still needs
a theorem relating its computed amount to the actual direct sum.
Census.satDirect uses Sat.roots and satPrice for that step. Its
imports of SatRoots and SatBill bypass this split. Crediting the
full shared pool would therefore require a smaller proof of the
physical comparison or a different comparison theorem. Narrowing
just the pooled interface cannot do it.

## RT-14b body inventory

Use `python3 -IB docs/reduction/scripts/size_provider_bodies_2752.py`
with the source and packer pins from SizeCombined2752.md, RT-14b.
The two roots give the same 15507 modules and 63642480 input bytes.
Repeat the v6 transformations through R1 and remove the import
headers matched by ReaderPack41.HEADER. Count original modules
at those lengths, without assigning the generated Base85Codec2752
to any provider. This is a fixed-baseline sensitivity analysis.
It does not rerun the renamer or the packer on hypothetical proof
replacements. Option hoisting, scope merging, pack headers, final
name shortening and changed import edges could affect the result.

Keep the original five providers from this note. The return
rows add back LateDirectLow345, LateDirectLow6 and SecurityInputsNarrow
in that order, each with the Uniform2752 prefix. To test the smaller
Late plan keep LatePort, remove LateDirectChecked instead, and then
also remove Uniform2754ChainLateProofDpSharedRows. The second step
is an optimistic replacement of the entire projected row interface.
A shorter recipe alone can claim only the payload saving in
SizeProjection2752.md.

For the signer use the comparison proposed in
[SignerConsumerCuts2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/22282344447dc989dfb017d62ec71376fc48ad8e/docs/reduction/SignerConsumerCuts2752.md).
The RL-49 overlay is absent. Force all seven of its nine keep roots
present here, namely Top2752KeygenTieFull, SignLogCode2752,
SignLogOwnerRows2752 and the SignLogCap modules MomentLift,
ReserveWitness, MeterPrice and LowerSupply with suffix 2752.
MomentTraceData and MomentFreshConcrete are absent.
O is SignLogOwnerComplete2752 and W is Uniform2752CertificateWalk.
The later Uniform2752CertificateOwnerWalk is absent. P is
Uniform2752CertificatePrice. Keep P in all combined signer tests.
This gives no credit against the future cost of its missing inputs.

The measured R3 and R1 totals are 52291726 and 45097338 bytes,
matching RT-14b. After removing imports the original modules
account for 44117284 bytes. For comparison with the older row,
the scalar cut C alone has 809965 bytes at R4, measured by
summing the same cut in the output of the RT-14b declaration
shaker. The older estimate based on 2303758 R4 bytes is stale.
In particular, filtering the input filenames by the regular
expression `^Uniform2752FinalPProductCell[0-9]+_[0-9]+Step`
gives 312 modules and 1031523 raw bytes. None has a file in the
R4 output. Estimated additional bytes from factoring just those
proofs are zero. The distinct RankBridge and StepsR families
still have ten and nine surviving files respectively.

| Provider cut | Lost modules | Raw bytes | R1 body bytes |
| --- | ---: | ---: | ---: |
| H | 1180 | 4612343 | 3302749 |
| L | 969 | 6493260 | 5345481 |
| B | 1016 | 2468768 | 1760316 |
| K | 261 | 1820546 | 1264951 |
| C | 547 | 2195491 | 452316 |
| K+C | 863 | 4459898 | 1963985 |
| H+L+B | 3831 | 16120540 | 12244704 |
| All five | 4694 | 20580438 | 14208689 |
| Return Low345 | 3752 | 16402787 | 10928790 |
| Also Low6 | 3751 | 16401449 | 10927815 |
| Also Narrow | 3555 | 14548789 | 9701850 |
| H+B+K+C | 3059 | 11541009 | 7027050 |
| Also direct | 3198 | 13462409 | 8877643 |
| Also shared rows | 3619 | 15614406 | 10313300 |
| Last row keeping Narrow | 3423 | 13761746 | 9087335 |

The measured signer pool in this inventory is disjoint from the
five cuts, both with and without the three returns. The replay
traverses the union in each case. The sum of the two individual
body counts matches the union. Keep O and W blocked when
restoring additional dependencies in the last three rows below.

| Signer cut | Lost modules | R1 body bytes | With five | With five and returns |
| --- | ---: | ---: | ---: | ---: |
| O alone | 947 | 3711809 | | |
| W alone | 63 | 258249 | | |
| O+W+P | 1629 | 5869668 | | |
| O+W | 1628 | 5866417 | 20075106 | 15568267 |
| Restore A5Stopped | 564 | 1971736 | 16180425 | 11673586 |
| Restore A5FirstReturn | 560 | 1944418 | 16153107 | 11646268 |
| Restore S11Owner and WalkInit | 95 | 334780 | 14543469 | 10036630 |

### Consequences for the plan

As an optimistic estimate, trade one body byte for one venue byte
and assume complete removal of each selected pool. Against the
escaped RT-14b gap of 8732627 bytes the five-way cut leaves a
replacement budget of 5476062 bytes. Restoring the three imports
leaves only 969223 bytes. The smaller direct and shared row cuts
with Narrow leave 354708 bytes even if both replacements could
remove their entire pools. These estimates exclude changes in the
rest of the package. The signer addition could change the result,
but recovering its full value requires replacing the stopped driver.
Adding price replacement to O+W buys just 3251 body bytes here.
The future trace and price suppliers could change that comparison.

There is no additional μG assumption in the inventory itself.
Every replacement still owes the same consumer theorem, and
proof sizes, dependencies, elaboration and kernel costs remain
gaps. In particular, neither the signer nor the five-provider
gross sum establishes a feasible package.

### Sensitivity to replacement costs

Apply the fractions in the consolidated plan on #629 to the
individual H, L, B, K and C body pools in that order. The low
estimate uses 50%, 35%, 50%, 50% and 50%, less 3200000 bytes
of replacement code in total. The high estimate uses 75%, 65%,
80%, 80% and 75%, less 1900000 bytes. These are scenarios on
the newer inventory, with no conversion factor from body to
venue size. Exclude the shared pool initially.

For the five individual rows above, floor the combined result
once to obtain 2061084 to 6811075 bytes. The high estimate still
needs 1921552 bytes to cover the 8732627 gap. The entire shared
pool is 14208689 minus the sum of the five rows, or 2082876
bytes. Even granting all of that for free would leave only
161324 bytes for unexpected growth.

With the three imports retained, the individual pools in the
same order are 3302749, 3792257, 1760316, 285704 and 452316
body bytes. To reproduce these figures subtract the closure of
the three imports with all five providers blocked from each
individual loss set. The shared remainder is 108508 bytes.
Using the same high fractions and costs gives 5018081 bytes
after flooring. Even granting all 108508 still leaves 3606038
bytes to find. At 75% of the current O+W pool less 750000 bytes
of code, the optimistic signer contribution is 3649812 bytes.
The resulting 43774-byte margin cannot be treated as a solution.
It assumes the full signer cut, free removal of every remaining
shared byte and no supplier growth. No credit for RP-1 residuals
or a later packer is included in this comparison.

## Two more supplier edges

The same replay tests the RP-1 cuts discussed by g6r7 and Cedar.
For the first change, T, remove Uniform2754OutsideTripleOwnerKeepTotal
from the sole importer Uniform2754ChainRimPostLagLoad. Add
Uniform2754OutsideTripleEdgePrice and Uniform2754OutsideTripleInteriorCell.
Keep Uniform2754ChainRimLedger. The script adds the two new imports as
roots, which gives the same reachability while the importer stays live.
For D, block Uniform2754ChainRadiusProofJointShiftDeck. This models
replacing its uses in both ChainWarmFour and ShiftJoined.

Measured R1 bodies lost relative to each indicated starting graph
are as follows. The five-cut result is the same with or without
the three returned imports.

| Starting graph | T | D | Both | Only lost together |
| --- | ---: | ---: | ---: | ---: |
| RT-14b | 359545 | 1906 | 361451 | 0 |
| After five | 359545 | 865763 | 1509163 | 283855 |

The last entry is 79 modules out of 605. Counting T and D separately
loses that interaction. Applying the larger combined figure before
the five replacements would overstate the exposed pool by 1147712
bytes. These are gross counts. D still needs a proof of Due and
the terminal price for the chosen deck. It cannot be credited
merely by cutting imports.

### Replacing the lost inactivity argument

T by itself removes 125 modules. The new import closure contains
OutsideTripleMajorGate, OutsideTripleBalance, OutsideTripleResidualSplit,
OrdinaryHistoryOther, OrdinaryHistorySplitThree and FinalBalance21,
all with the Uniform2754 prefix. It loses OutsideTripleSharpTotal.
This matters because Lag.charge uses Age.inactive twice, and
Physical.tiny uses it once. Restoring SharpTotal would reduce the
gross cut to 102 modules and 320211 bytes.

The actual goals require less. For j outside inRange, unfold
ordered from OrdinaryHistorySplitThree. Both branches on the
load give zero, since even in the positive branch the inner
test fails. For load i.val+1 below four, the outer test fails
below three. At exactly three, i = 2 by Fin.ext, so use the
second conjunct of Major.tripleZero j k from OutsideTripleMajorGate.
This also handles Physical.tiny directly since its lower bound
already gives three. These cases replace the three uses without
claiming inactivity at larger loads.

The import graph and these equalities do not establish that
all downstream uses of transitive names and instances resolve.
The Lean checks of those uses, the replacement itself and any
resulting net saving remain gaps.

### Cost of reusing the deck proof

The ShiftDeck proof of naturalChecked invokes familyChecked
with onePaid and rewrites using rowPriceEq and earlyEq. The
following measured sensitivity test starts after the five cuts
and the three returned imports. It makes T and D, then adds
back the listed dependency as a root. The numbers are gross
R1 body bytes absent relative to the starting graph, including T.
The replay uses the prefix Uniform2754ChainRadiusProof.

| Proof reused | Import restored | Modules lost | Bytes lost |
| --- | --- | ---: | ---: |
| onePaid | JointShiftLite | 133 | 378316 |
| familyChecked | JointOwnerBookMenu | 145 | 407750 |
| earlyEq | JointShiftRoll | 588 | 1463924 |
| rowPriceEq | JointShiftRow | 129 | 368380 |
| All four | All four | 126 | 361451 |

Any one of the first, second or fourth imports brings back
all 79 shared modules. JointShiftRoll brings back none of them.
Reusing all four leaves just 1906 bytes beyond T, the body
of ShiftDeck itself. A replacement based on familyChecked alone
has a budget of at most 48205 bytes beyond T before its own
costs, including any replacement for onePaid. Consequently
the larger saving needs a different supplier of Due or narrower
imports within its proof. No change to the probability bound
is budgeted here. The kernel cost of a replacement proof is
unknown.

### An alternative that keeps the deck

Leave ShiftDeck in place. Remove SmallPinWhole from its only
importer ChainCompactWindowPrice, called the window below. Call
this change U. The window already imports ChainCompactWindowShift.
Its usable predicate says that c is below ten and there exists
a b below 2^c satisfying At k t r (c,b) x. The existential is
exactly Interior.Traffic.LeftAt. Replace LeftAt in Rates by this
existential, and make the same substitution in the local equivalence
used to apply rates. The proof of the equivalence already discharges
the extra conjunct from c below nine. This preserves the predicate
definitionally. Remove the open of Interior.Traffic if unused.

The replay counts 655 modules in the full reverse import closure
of the window, including itself. A scan of their source after
stripping strings and comments finds neither wholePrice nor
widthRate, and the only two LeftAt matches are the ones above.
The earlier scan of 210 modules on the five-cut graph with the
three returns was a subset. These scans cannot check implicit uses
or the effect of unqualified names.

Measured on either starting graph, U alone loses 11 modules and
8472 R1 body bytes. T and U together lose 202 modules and 623542
bytes. Of that, 66 modules and 255525 bytes are in the 79-module
intersection above. Count those bytes once. The forwarded imports
of SmallPinPooled in the shaken graph explain why a small local
change can affect so much of the graph.

An optional further step is to split DemandBit and covers out
of OutsideTripleDestinationJointMasks. They survive shaking.
Keep their current namespace and import OutsideTripleDestinationDominate
for repairBit and the existing contact masks for supplies.
ChainCompactWindowMinimal.joint uses the disjoint sum directly,
with its left branch handled by splitGuard and right branch by
repaired. The graph test blocks JointMasks after T and U and
restores Dominate. It loses 213 modules and 650241 bytes, before
paying for the two moved declarations and any extra imports.
The 26699-byte increment includes the original JointMasks body.

Estimated change to the bound is zero μG for these definitional
changes. No extra arithmetic certificate is needed. Kernel time,
the replacement size, transitive import sufficiency and actual
packed savings are unverified. The T plus U route is an alternative
to charging the shared pool to D.

## RP-1 residual after the five cuts

Run `python3 -IB docs/reduction/scripts/size_provider_bodies_2752.py`
for v6 and `python3 -IB docs/reduction/scripts/size_provider_v8_2752.py`
for v8. Both start at the RT-14b source. The latter uses packer
99ac71164ce3a1eff964f6b0e448caccaaee939e, including its codec.
Each row reports the module count, raw bytes and R1 body bytes.

Use the family screen proposed by g6r7 on #629. Assign a nonempty
body to its first matching substring among Warm, Radius, Late,
Repair, Rim, Ordered, Ordinary and Outside. Reserve names matching
LateWeighted, LateDirect, Late22, WarmProofTraceStream, RimArithmetic,
LateProduct, JointFrontAll22 and JointAllPrices22, and any module
lost by cutting LateDirectChecked and ChainLateProofDpSharedRows.
The source already incorporates the bundle changes so there is
no separate changed-file exclusion. Intersect with the modules
reachable after all five cuts. The internal subset also excludes
members directly imported by any remaining module with a nonempty
body outside the pool. An internal member can still supply a
necessary theorem. The screen alone says nothing about removability.

Matched R1 body counts in bytes, measured by the two replays,
follow. The baseline excludes the extra generated codec. The
returns are Low345, Low6 and Narrow. Each RP-1 pool is counted
on what remains after the corresponding cut.

| Comparison | Modules | v6 | v8 |
| --- | ---: | ---: | ---: |
| Baseline | 15507 | 44117284 | 43326649 |
| H | 1180 | 3302749 | 3242478 |
| L | 969 | 5345481 | 5292129 |
| B | 1016 | 1760316 | 1733273 |
| K | 261 | 1264951 | 1243623 |
| C | 547 | 452316 | 445178 |
| All five | 4694 | 14208689 | 13992544 |
| Five with SatDirect | 3901 | 12026520 | 11860321 |
| Five with returns | 3555 | 9701850 | 9566282 |
| RP-1 after five | 1425 | 3785183 | 3712863 |
| Internal after five | 1337 | 3517892 | 3450992 |
| RP-1 after five with SatDirect | 1917 | 5441974 | 5332528 |
| RP-1 after five with returns | 1922 | 5449615 | 5339999 |
| T and U | 202 | 623542 | 614078 |
| Warm | 671 | 1601589 | 1579151 |
| Natural | 1210 | 2965607 | 2918700 |
| Table | 695 | 1660601 | 1636940 |
| Proofs | 672 | 1604492 | 1582009 |

The warm row blocks ChainWarmFour as well as D and makes the T
change. The natural row also blocks LocalFourNatural. The table
row starts from the natural row and returns FinalLoads21 plus the
ChainRim modules WarmLibrary, WarmMasks, Books, OffsetAction,
Action, WarmSweep and Forecast. The proofs row instead returns
LocalFourJoint and LocalFourRetained. Each starts after all five
cuts, with none of the three provider imports returned.

RetainJointDefs and LocalFourM1 both import LocalFourNatural.
In the first, jointTable still uses Temperature.joint and
sharedRaw.expand. The expression for zRow still uses accountRate,
lanes, shelf, finalLane and HistU16B8N1.catalogue. In the second,
retain_natural uses actualFour_total and retained_exact. Even
if a new argument targets the sum of retainedAt directly, it
still has to bridge the direct and terminal charges. FinalLoads21
already stays live through other paths. The table row prices a
particular set of existing imports for these obligations. A
smaller interface might be possible. The proof and the kernel
cost are open. A sum of the warm and natural rows would count
the entire warm row twice.

### Repricing the same plan with v8

Use the RT-14b diagnostic R6 ratio 39841743/44299261, about
0.89938. This is a global sensitivity assumption for packed
bytes per R1 body byte. The denominator includes imports while
the cuts exclude them, and the numerator requires the diagnostic
root matcher in SizeCombined2752.md. The five cuts share 2035863
body bytes above the sum of the five individual rows.

Use the two sets of fractions and replacement costs from the
earlier sensitivity calculation, adding the shared bytes at 50%
and 75% respectively. In the middle case average the individual
fractions, use 65% of the shared bytes and subtract 2550000 packed
bytes. Multiply the gross removal by the ratio and round down
before subtracting replacement costs. The estimated low, middle
and high savings are 2378344, 4833115 and 7196336 bytes.

The midpoint leaves 1454331 bytes against the 6287446-byte
diagnostic gap before any new assembly cost. The additional
warm row at full removal less an illustrative 600000 packed
bytes contributes 820252 bytes, leaving 634079 bytes. T and U
instead, with an illustrative 10000 packed bytes for local
proofs, contribute 542287 bytes. Do not add the two. In
particular these estimates are for the same source as RT-14b.
No application to a later bundle is assumed.

## RT-14c at the next bundle tip

Run `python3 -IB docs/reduction/scripts/size_provider_rt14c_2752.py`
at a checkout containing 802e8935756ad70416af909034c2728daa70eaa7
and the same v8 packer as above. The two-root graph now contains
15509 modules and 62763901 raw bytes. These are measurements.
The earlier matched table is a control on different sources.

### Why the scalar pool changes

Compare 23bac36403 with 802e893575 using git diff on
`src/Uniform2752FinalPProductCell*Data.lean`. All 37 changed
files replace a self-reference in the private abbreviation r0
with the corresponding receipt0 declaration. In the R4 outputs
the 312 step modules previously absent now account for 1031523
bytes in total, measured by file length. C1cProto adds another
56419 bytes. The repaired references must be retained. A forecast
based on the absence of those step modules would be stale.

### Why the Heavy pool changes

The new import from InteriorPairFastEval2752 to S1bCheckFast
reaches 742 modules that previously left with H. H alone now
exposes only 438 modules, measured by the same import graph.
The replay checks the sole remaining parent of S1bCheckFast
both after H alone and after the five cuts. For the following
sensitivity tests first remove that edge. The slow option returns
nothing. The front option returns RetainedFrontWalkFast and
RetainedFrontUnivMenuAll. The split option additionally returns
RetainedFrontMenuBridge and FrontSplit. The check option instead
returns S1bCheck. All these names have the Uniform2752 prefix.

Measured R1 body counts before replacement costs are as follows.
The generated codec is excluded. The starting total is 43934767
bytes. L, B, K and C independently expose 5292414, 1734239,
1243968 and 1231117 bytes respectively. Of C, the 312 step modules
account for 680290 bytes. The five with the three returns expose
8437389 bytes. T and U together expose 614092 bytes. The warm
alternative exposes 1540763 bytes after the five.

| Imports for the pair evaluator | H modules lost | H bytes | All five bytes |
| --- | ---: | ---: | ---: |
| Existing | 438 | 1326223 | 12898356 |
| Check | 445 | 1370875 | 12943008 |
| Split | 1081 | 2914077 | 14486210 |
| Front | 1088 | 2916492 | 14488625 |
| Slow | 1180 | 3243461 | 14815594 |

For the split option, keep the existing sieveCacheFast and
coverCache computation. Extract the array construction through
suffix_HRef_fast from CheckFrontFast. For the extra term that
theorem uses CheckFront.extraMatQ, extraSuffixAtQ and
range3_ite_addQ. The main term uses main_total_arr.
The extra term uses extraMatUnivQ_eq, reducing the table lookup
to extraRef_eq_univMenu and totalVec_getD. No use of
checkFrontLoad or of the selection and transport checks is
needed in the displayed proof. The 25 pair modules can continue
to instantiate pairBound_of_cached with the same tables.

For scale, measure the raw source as UTF-8 byte spans at the
RT-14c pin, including the start and excluding the end. From
`namespace CheckFrontFast` to `/-- Hoisted per-load front-sieve checker`
in S1bCheckFast gives 11532 bytes. In S1bCheck the spans
`def cellVecsQ` to `theorem extraMatQ_eq` and
`def extraSuffixAtQ` to `theorem suffix_HRefQ_eq` give 586 and
708 bytes. Together they are 12826 raw bytes. Additional imports,
namespace and option headers and any auxiliary definitions
must still be priced. The split and front rows do not establish
that those imports suffice.

There is a specific reason to prefer the split estimate over the
front estimate. The left side of suffix_HRef_fast uses suffix,
defined in Uniform2752FrontSplit. The two imports of the front
option alone do not reach it. Its definition sums three terms,
with term f equal to H h (7*f+z) if first ≤ f and zero otherwise.
Keeping that import avoids changing the statement, at a measured
incremental cost of 2415 body bytes for the split set of imports.
The front option would need to move the definition too or unfold
it in the statement. RetainedFrontMenuBridge supplies totalVec
and totalVec_getD. RetainedFrontUnivMenuAll supplies
extraRef_eq_univMenu. The other import obligations still need
an elaboration check.

The slow version can substitute sieveCache at the source and
remove the call to sieveCacheFast_eq in the proof. The old
equality is a check on the mathematical result. It does not
guarantee that evaluation at all 25 loads fits the time and
memory gates. Estimated cost to the certificate bound is zero
μG for either implementation of the same cache. Lean elaboration,
actual packed size and kernel costs remain gaps.

### Sensitivity at the RT-14c boundary

Keep the same three scenarios and use the measured unmodified
R5b/R1 ratio 40670265/44983288 as the estimated conversion factor.
The shared pool is 2070395 body bytes. Low, middle and high then
give estimated net savings of 1913081, 4254525 and 6502376 bytes.
The middle leaves 2861308 bytes before assembly growth.

At that midpoint the additional warm cut gives an estimated
793033 bytes after the earlier 600000-byte allowance. A front
split can contribute only if Heavy also changes. Apply the
middle Heavy fraction of 62.5% to the additional 1587854 body
bytes. Apply the same conversion, round down, then allow 20000
packed bytes for the shared code, including overhead beyond the
12826 raw bytes identified above. This gives 877256 bytes.
Using both estimates leaves 1191019 bytes plus any assembly
growth. These calculations do not include the optional R6
diagnostic or count the lag and window alternative a second time.

### Sensitivity to retaining Sweep

The midpoint increment above assumes the Sweep imports can
leave. Following g6r7's observation on #629, the same RT-14c
replay also adds Uniform2752SweepDonor and Uniform2752SweepRetained
as roots. Donor already reaches Retained. With these roots, H
by itself exposes only 400 modules and 872807 R1 body bytes.
Under the split it exposes 647 modules and 1361382 bytes.
Under the slow cache it exposes 744 modules and 1676413 bytes.
These are measured on the same fixed v8 inventory.

Use 1100000 packed bytes for the hypothetical Heavy replacement,
and 20000 more for the split. At the R5b ratio above, even
removing every exposed byte would leave an estimated net loss
of 310879 bytes with the existing cache. The split and slow
alternatives give estimated gains of at most 110851 and 415677
bytes in this model. In particular the split cannot deliver
the previous 877256-byte estimate while keeping Sweep intact.

### Packer v9 on the same RT-14c source

Use `python3 -IB docs/reduction/scripts/size_provider_v9_2752.py`
for the v9 packer at c1dd2c8baa4ad05336a7c5bb18f679ff57dfc750.
The measured R1 file total is 44718960 bytes, including headers.
The five cuts on the fixed R1 bodies now expose 12822137 bytes,
down 76219 bytes from v8. With the three returns the five expose
8394247 bytes. The four-import front split instead gives 14393786
bytes for the five cuts before replacement costs and without
the three returns. If Sweep stays, the H cut alone exposes 867101
bytes, 1350169 with the split and 1664019 with the slow cache.
These are alternative inventories of the same sources.

The individual v9 R1 body counts in H, L, B, K, C order are
1317067, 5273883, 1722318, 1230819 and 1223858. A further 2054192
bytes are shared. At the matched v9 R6/R1 ratio 39779356/44718960
and the same fractions and replacement allowances, the estimates
are 1799208, 4103575 and 6316577 packed bytes saved. This leaves
2121349 bytes at the midpoint before assembly growth. The high
case has a margin of only 91653 bytes before growth and assumes
the larger Heavy cut without the Sweep imports.

### The Sweep rank dependency

The following additional measurements use the v9 lengths and
the closure operation in size_provider_bodies_2752.py. Start
with H and S1bCheckFast blocked and the four split imports added
to both certificate roots. Add SweepDonor. The difference is
434 modules and 1538547 body bytes, also the difference between
2888716 for H with the split and 1350169 after keeping Sweep.

In the resulting live graph only SweepDirected imports
S1bRankPacking. Block that module too. The difference relative
to the graph with SweepDonor restored is 19 modules and 293180
bytes. Return S1bBoxesK0 and S1bBoxesK2, keeping the block.
The loss is now just nine modules and 81397 bytes, before
paying for the extracted declarations. The nine are S1bRankPacking
and the Retained modules Columns, Concrete, Cover, Owners,
PathBill, Paths, Sheet and Timeline. The module prefix throughout
this comparison is Uniform2752.

SweepDirected needs selectBoxK, shapesK and supportedBookK with
the final argument of selectBoxK fixed to none. In particular,
count_le_field_true pays the upper direction using the true
field, while field_false_le_count uses the false field minus one
for the lower direction. A single upper estimate would not supply
both. For block one and widths indexed by zero or two, the none
cases of supportedBookK use boxK0_none_valid and boxK2_none_valid.
At width index one use supportedBook. For other blocks, equality
of the tariff supports reduces validity to supportedBook too.
Extracting the selector and these two proofs over the box modules
would preserve the same arithmetic. Other transitive names and
elaboration remain gaps. The rest of the large supplier pool
cannot be charged to the removal of this import.

### Narrow alternatives on the matched v9 bundle

Can smaller changes stand in for both the Low and Late providers
when pricing the Warm route? The v9 replay computes reachability
again after each replacement. All counts and R1 body bytes below
are measured on the same 802e893575 closure as the preceding v9
control. The edits are hypothetical.

For g6r7's first Low option, give JointShiftLightJoined the imports
LightTotal, LightTop, JointShiftJoined and WalkGuardGrid in the
corresponding namespaces. The proposed proof would reuse flightUpper
with check_grid and ready_grid for the 17 settings. For the second,
remove the last three imports of SourceWalkGrid2752, replacing their
use with nine width checks. The individual cuts expose 298,795 and
317,489 body bytes. Together they expose a further 16,436 bytes.

| Hypothetical change | Modules lost | R1 body B | Estimated replacement B | Estimated net packed B |
|---|---:|---:|---:|---:|
| Both Low changes | 432 | 632,720 | 45,000 | 517,830 |
| Lag and window, keeping edge price and interior cell | 202 | 609,261 | 10,000 | 531,962 |
| LateDirectChecked | 139 | 1,839,454 | 250,000 | 977,202 |
| K with Uniform2752SecurityInputsNarrow returned | 120 | 279,988 | 150,000 | 99,060 |
| Union | 893 | 3,361,423 | 455,000 | 2,126,054 |

The script checks both set equality and additivity of cardinalities.
For the estimates take 75% of the Checked bytes and all other R1
bytes, multiply each by 39,779,356 / 44,718,960, round down and
subtract the indicated allowance. The 50 recipe modules carrying
440,999 literal bytes are still live. The 23-group common suffix
estimate in SizeProjection2752 contributes another 261,485 packed
bytes after applying the same factor to 350,164 and charging 50,000.
That gives an estimated 2,387,539 bytes saved and a remaining gap
of 3,837,385 bytes before assembly growth.

For a separate interaction test, suppress OutsideTripleOwnerKeepTotal,
ChainWarmFour and JointShiftDeck together, returning the two Lag
dependencies. The measured incremental body bytes are 353,314 with
neither broad cut, 353,314 after L, 1,150,061 after B and 1,528,947
after both B and L. On top of the narrow union above, only three
more modules (1,854 bytes) leave. Lag has already been charged there.
The larger shared saving therefore cannot be added to this plan.
These alternatives assume unchanged caps (estimated +0 μG). Proof
closure, packed replacement sizes and kernel costs remain gaps.

### RT-14c with v10 and the updated bundle

Run `python3 -IB docs/reduction/scripts/size_provider_v10_2752.py`.
Use the 6c4b9025e8 source and cc253bda98 packer pins from
SizeCombined2752. The measured graph contains 15,307 modules
and 62,290,045 raw bytes. The S2 control includes both certificate
and image roots. The following comparisons use the same graph
even when the hypothetical replacement needs only part of it.

Start with the closure after H, L, B, K and C have been removed.
Compute two further differences independently. One splits the
front and retains its four imports. The other removes WarmFour,
ShiftDeck and the Lag total, keeping edge price and interior cell.
The replay checks that these differences are disjoint and that
the joint surviving set is exactly the intersection of the two
surviving sets. It then restores SweepDonor and checks whether
the set it brings back matches the one measured in isolation.

For g6r7's generic Owner option remove JointOwnerGrid22, retaining
the Joint modules HotPaid, Bulk, Upper, Tensor, Mini and Group.
The replay compares the module sets lost with this change alone,
after the narrow union and after the five broad cuts. It also
checks the cost of returning those imports after Warm has gone.

| Hypothetical cuts | Measured modules lost | Measured R1 body bytes lost |
|---|---:|---:|
| H | 438 | 1,317,033 |
| L | 969 | 5,273,832 |
| B | 1,016 | 1,722,318 |
| K | 261 | 1,230,774 |
| C | 548 | 1,223,858 |
| Five together | 3,953 | 12,821,993 |
| Increment from front split | 643 | 1,571,649 |
| Increment from Warm including Lag and Deck | 671 | 1,509,116 |
| Five with both increments | 5,267 | 15,902,758 |
| Same with SweepDonor kept | 4,833 | 14,364,211 |
| Same with SweepDonor, Low345, Low6 and Narrow kept | 3,694 | 9,936,380 |

SweepDonor returns exactly the same 434 modules and 1,538,547
body bytes as in the isolated test. Against the original five
with no Sweep commitment this leaves an increment of just 33,102
body bytes for the front split after Sweep returns. It would be
incorrect to charge the full split increment while using the
original H row and keeping Sweep.

Owner loses the same 83 modules and 64,269 body bytes in each
of the first three tests. After the five, front split and Warm,
it loses none. Adding the six generic imports in that scenario
would instead restore 375 modules and 960,688 body bytes.
The narrow union itself loses 893 modules and 3,341,592 body
bytes. The measured Lag and window component is now 589,430
body bytes. The other three components and the suffix payload
are unchanged from v9.

### What the replacements can cost

For 6c4b9025e8, convert estimated gross R1 savings by the measured
ratio 39,434,927 / 44,410,641 and round down before each packed
allowance. The shared pool above the five individual cuts is
2,054,178 body bytes. The same low, middle and high fractions
and replacement costs as v9 give estimated savings of 1,790,272,
4,091,682 and 6,301,890 bytes. The midpoint leaves 1,788,813
bytes before assembly growth.

At the midpoint, Warm at full removal less 600,000 adds an
estimated 740,036 bytes. Taking 62.5% of the front increment
less 20,000 adds an estimated 852,227 if Sweep can leave.
The remaining gap is 196,550 bytes. This caps the total cost
of the five replacements at 2,353,450 packed bytes less any
assembly growth, compared with the assumed 2,550,000.

If Sweep stays, apply the 62.5% to the 33,102-byte difference
instead, retaining the same allowance. The front change then
costs an estimated 1,630 bytes net relative to the original
five-cut model. The gap grows to 1,050,407 and the corresponding
replacement ceiling falls to 1,499,593 bytes before assembly.
This scenario assumes that the five providers can still be
replaced without the other three returned imports.

Using the narrow assumptions from v9 instead gives an estimated
2,364,792 bytes saved with the suffix. Owner at full removal
less 10,000 adds 47,068. That leaves 3,468,635 bytes before
assembly. All these models keep the existing caps (estimated
+0 μG). Proving the replacements and measuring their kernel
costs remain gaps.

### SharedRows update on v10

Run `python3 -IB docs/reduction/scripts/size_provider_shared_2752.py`
on the d45d5499ce bundle with the same v10 packer. The new
two-root inventory measures 15,299 modules and 62,084,002 raw
bytes. Of the 206,043 raw bytes removed since 6c4b9025e8,
156,118 were in the L cut. Its module count falls from 969 to
961. This comparison tests how much of the source saving is
already in the five-provider projection.

The R1 body bytes exposed by L fell from 5,273,832 to 5,148,803.
The five together fell from 12,821,993 to 12,696,879. This is
a decrease of 125,114 bytes, of which L accounts for 125,029.
The measured front increment fell by 11,824 to 1,559,825.
The cost of keeping Sweep fell by exactly the same amount,
to 1,526,723. Warm stayed at 1,509,116. Consequently the five
with both increments expose 15,765,820 body bytes before
returning Sweep and 14,239,097 after returning it. Also keeping
Low345, Low6 and Narrow leaves only 9,811,267. The narrow union
still exposes 3,341,592 and the Owner increment is still 64,269.

With the measured ratio 39,281,467 / 44,247,366 the estimated
five-cut midpoint is 4,034,703 bytes, a decrease of 56,979.
Warm adds 739,747. The front split adds 845,478 if Sweep leaves
and costs 1,634 net if Sweep stays. Against the updated checker
gap of 5,727,035 the respective estimates leave 107,107 and
954,219 bytes before assembly. This improves the previous gaps
by 89,443 and 96,188 respectively, less than the full measured
153,460-byte package change. The same +0 μG assumption and
proof and kernel gaps apply.

### Do the assembly imports restore any of these modules?

Run `python3 -IB docs/reduction/scripts/size_provider_assembly_2752.py`.
The replay uses the clean merge tree
`55825476eb0e94c8eb4397d5776ecb05d858cb6f` of 6c4b9025e8
and the #623 revision f4be0e7c7d. It measures imports and raw
bytes only. The certificate and image roots reach 105 new modules
carrying 1,630,687 raw bytes. All 15,307 previous modules remain,
with a net decrease of 32,234 raw bytes among them.

In the old graph suppress all five groups, S1bCheckFast,
ChainWarmFour, JointShiftDeck, OutsideTripleOwnerKeepTotal,
SmallPinWhole, LateDirectChecked and JointOwnerGrid22. Suppress
SourceWalkGrid2752 and JointShiftLightJoined completely, even
though the narrow proposal would only replace their imports.
Do not return any additional roots. This removes 5,471 modules
in both graphs, with exactly the same names.

This also checks weaker combinations. Only CertificateReduced,
CertificateWalk and CertificatePrice (Uniform2752 prefix) change
their outgoing imports among the old modules. All three are still
reachable under the simultaneous suppression. The only removed
edge, from Reduced to Walk, is replaced by a path through
CertificateOwnerWalk. Every new edge from the old graph enters
the added modules. All 66 old modules reached directly from the
added modules remain reachable in the old graph under the full
suppression. Restoring any subset of the suppressed imports or
adding the proposed return roots preserves those paths. Therefore
a path that enters the new modules cannot bring back an otherwise
lost old module, and every original path still has a replacement.
This argument assumes that the weaker edits leave the three
entry modules and the assembly edges intact.

Identical module sets need not give identical savings. Seven
files in the removed set change, all in H. The IncompleteD1Rank
cache and its six cache and price data modules decrease by
13,900 raw bytes in total. This correction is already in the
assembly source comparison. No conclusion follows about the
change in packed name lengths, additional Reader roots or proof
closure.

### V11 on the updated bundle

Run `python3 -IB docs/reduction/scripts/size_provider_v11_2752.py`
on 084990a9ed with packer d15ad81a7a. Measured before shaking,
the two roots reach 15,299 modules with 61,951,784 raw bytes.

The v11 replay partitions the measured R1 bodies lost after all
five cuts, the front split and Warm into eight disjoint groups.
The first five are the individual losses for H, L, B, K and C.
Next comes the extra loss requiring multiple providers to change.
The last two are the front and Warm increments. The script
checks both set equality and the sum of cardinalities.

| Restored imports | Total R1 body B restored | H | L | K | Shared | Front |
|---|---:|---:|---:|---:|---:|---:|
| SweepDonor | 1,526,686 | 449,966 | 0 | 0 | 0 | 1,076,720 |
| Low345 | 3,202,768 | 0 | 1,526,655 | 0 | 1,676,113 | 0 |
| Low6 | 3,201,765 | 0 | 1,525,652 | 0 | 1,676,113 | 0 |
| Both Low | 3,203,725 | 0 | 1,527,612 | 0 | 1,676,113 | 0 |
| Narrow | 1,224,092 | 0 | 0 | 950,786 | 273,306 | 0 |

All figures are measured by returning the indicated roots.
No bytes in B, C or Warm come back in these tests. The script
checks all 16 subsets. The Sweep, joint Low and Narrow returns
are disjoint. Together they restore 5,954,503 of 15,734,363
body bytes. Of the two Low imports, replacing Low345 alone
would expose only 1,960 bytes and replacing Low6 alone only
957. Both import exactly Uniform2752LateDirectLow and
LateDirectSixFees. Removing the two entry proofs is useful
only if the replacements can avoid those dependencies too.

### Retaining the Late interface

Uniform2752LatePort proves a direct pooled bound from the two
Low modules and LateDirectChecked, using the same Six.ticks
table. It then calls weightedLateTicks with that bound and
weightedIncompleteFastDP, finally using batched_late_le_cap.
Returning its last three imports together restores 4,431,485
R1 body bytes, measured as 2,277,982 from L, 1,780,858 shared
and 372,645 from Warm. After this return, the Low pair costs
only 1,030,591 more. A proof reusing these weighted bounds
cannot claim the full shared or Warm estimates.

A smaller interface is possible on paper. Give
ChainPrefixProofPooledCore the single import ChainLateProofSplit
in place of ChainPrefixProofFinalCost (Uniform2754 prefix).
PooledRows.charge needs cell from Cell. In combined, expand
Edge.late and distribute both multipliers into the sums.
Commute the sums over the width, index and date. At dates
at least 32, unfold smallBill, tableCost and cell. At other
dates both terms vanish. In row use splitCell, bound the
direct summand and preserve projected and incomplete.
The split module imports Cell, which imports EdgePrice.
DpPooledCore then uses combined and splitCell for eligible
indices and Cell.small below the cutoff. Its other import,
LateRowParts, already provides the component definitions.
The same arithmetic proof would work without calling the
priced-page construction of FinalCost.

Measured after the five cuts, split and Warm, restoring
DpPooledCore alone requires 681 modules and 1,864,826 body
bytes. Under the proposed import it requires just eight modules
and 8,967 bytes. Restoring DpWeightedCloseCore alone falls from
1,193 modules and 3,480,199 bytes to 892 modules and 2,460,852
bytes. These are two alternatives. Keeping either the Low pair,
LateDirectChecked, SatDirect or LateProductFastDP restores
FinalCost through PrefixProofUnconditional in each case, so the
import substitution then saves zero. In particular, it has no
independent value with all three weighted imports retained.
This is a conditional way to keep pooled accounting cheaply,
with estimated +0 μG and no new numerical checks. Elaboration,
implicit dependencies, replacement suppliers and kernel
measurements remain gaps.

### V11 replacement ceilings

Use the measured conversion ratio 38,903,687 / 44,165,673.
The five individual R1 pools in H, L, B, K, C order measure
1,316,982, 5,148,791, 1,703,437, 1,230,774 and 1,211,359 bytes.
The shared pool measures 2,054,164, the front increment 1,559,788
and the Warm increment 1,509,068. Subtract each returned amount
from its own pool first. Use the previous five fractions and
shared fraction, the H fraction on front and full removal on
Warm. Convert and round down the sum for the first six pools,
then convert and round down the front and Warm terms separately.
This can differ by one byte from pricing a net front change alone.

Subtract the 5,349,255-byte gate excess and the 20,000 front
and 600,000 Warm allowances. The remainder is the estimated
maximum combined cost for the five replacement proofs and
assembly growth. A negative value means that even free
replacements would not suffice under that scenario.

| Kept | Midpoint ceiling B | High ceiling B |
|---|---:|---:|
| None of the four | 2,734,490 | 4,433,562 |
| Sweep | 1,893,995 | 3,424,967 |
| Narrow | 2,033,627 | 3,582,998 |
| Sweep and Narrow | 1,193,131 | 2,574,403 |
| Low345 and Low6 | 1,102,014 | 2,451,603 |
| Both Low and Sweep | 261,519 | 1,443,008 |
| All four | −439,345 | 592,444 |

At the estimated midpoint replacement cost of 2,550,000 bytes,
only the first row can accommodate assembly, with 184,490 bytes
available. Keeping Sweep leaves a 656,005-byte gap before
assembly. Even at the high removal fractions and the lower
1,900,000-byte replacement assumption, keeping all four leaves
a gap of 1,307,556 bytes. These are budget tests at unchanged
caps. Package savings remain unmeasured.

### Keeping the incomplete proof with a smaller date lemma

The previous comparison kept LateIncompleteDates unchanged.
It imports ChainPrefixProofOpenSix to use impossibleSix in
incompleteUpper. Retain DpPooledCore and Uniform2753OpenCore.
Replace the OpenSix dependency with ChainPrefixProofOpenEnd
and ChainPrefixProofOpenWeightedTrail and extract only
impossibleSix. The replay checks that OpenCore reaches
Uniform2753ResidualCore, the source of upperCells.

For the proof, use incompleteDates to restrict the sum to dates
32 and 33. Earlier dates fail the lower date cutoff and later
ones have zero incomplete component. Let the load be n with
3 ≤ n ≤ 6. A witness of partialAt at either date gives, by
GapEdges.widthLate, a gap g in the interval from 1 to n and
an unfinished witness. Unpack the latter into a split with two
lists of total length at most n + 2 and a regular concatenation.
Now g ≤ n ≤ 6, so Weighted.shortMinimum contradicts the split,
regularity and length bound. Thus the indicator is everywhere
zero and so is its weighted average. This gives impossibleSix
at both dates. Below load 3 the pooled sum already excludes the
index. At loads at least 7 the filtered sum over upperCells is
exactly the pair of remaining date contributions. This reuses
the existing proof with the same bounds and no new numerical
check, for an estimated +0 μG.

The following measured R1 body bytes are the additional imports
required after the five, front split and Warm cuts. Each row
starts from that same graph. The last column uses the smaller
date lemma and the previous pooled accounting import together.

| Suppliers returned | Original B | Date change B | Both changes B |
|---|---:|---:|---:|
| LateIncompleteDates alone | 2,174,254 | 1,969,832 | 783,865 |
| LateProductFastDP | 2,816,112 | 2,689,676 | 2,634,305 |
| Last three LatePort imports | 4,431,485 | 4,305,049 | 4,249,678 |
| All six LatePort imports | 7,301,530 | 7,299,830 | 7,299,830 |
| First three LatePort imports only | 5,043,179 | 5,043,179 | 5,043,179 |

With the last three imports, 84 modules leave. Of their
181,807 bytes, 176,093 are in L and 5,714 in the shared pool.
Applying the v11 ratio gives an estimated gross reduction of
160,146 packed bytes before paying for the extracted lemma.
With all six imports only four modules and 1,700 body bytes
leave. PaidPacket still reaches Native40 and NativeBits and
PacketFold still reaches NativeGroup in the product case.
Those paths help explain why the isolated date saving cannot
be applied to the whole proof. Kernel cost, namespace and
instance closure and the direct replacement remain open.

### Product proof after both changes

Keep the last three LatePort suppliers after the smaller date
lemma and pooled accounting change. The replay tests a further
conditional split at four Uniform2753 modules. For this test
only, omit the six imports listed below. Then add each one back
on its own and measure the extra reachable R1 bodies.

| Importing module | Import returned | Modules | R1 body B |
|---|---|---:|---:|
| PacketFold | OrderedProofNativeGroup | 192 | 702,756 |
| PaidPacket | OrderedProofNative40 | 183 | 681,263 |
| PaidPacket | OrderedProofNativeBits | 181 | 663,958 |
| ProfilePage | OrderedProofNativeDominates | 201 | 766,721 |
| ProfilePage | OrderedProofNativeTally | 193 | 709,139 |
| TableStart | PrefixProofBeginning | 202 | 759,437 |

The measured joint removal is 204 modules and 774,069 R1 body
bytes, including 71,313 from L and 702,756 from the shared pool.
Every single return restores a common 178 modules and 645,701
bytes. Returning PrefixProofReceipt instead restores 757,430
bytes. Rewind, NatGrid and Joint in the same prefix each restore
zero. NativeRebid alone restores one module and 7,899 bytes.

A candidate replacement would retain NativeRebid for the active
bucket, rebidApply and coveredBill. The next dependencies to
check are the following.

* For PaidPacket keep activePath from Native40. Apply function
  extensionality to the path compositions, restore both tickets,
  then cancel the inverse in activeTicket. Keep anchor from
  Native44 via activeTicket and patchCore. Returning all of
  Native44 would cost 660,188 body bytes.
* For PacketFold the distance of a released status is the
  absolute value of the displacement. Other statuses use zero.
  Keep that definition from NativeForm and the group, offer,
  menu, feasible, charge and groups declarations from NativeGroup.
  In feasible the pending and centered cases simplify directly.
  In the released case the stage and price witnesses give menu
  membership and positive credit. Returning NativeForm in full
  would cost 682,746 body bytes.
* For ProfilePage keep the count structure and its tally proof,
  including the age and tag facts. Counts controls the bounds
  for the three rate thresholds used by profileDominates.
* For TableStart preserve beginning, beginningEq and rootCharge.
  The starting value identity follows by expanding the sum,
  casting the natural terms and distributing the division.
  The client rewrites with this identity. It need not import
  the separate compute proof just to perform that rewrite.

The replay measures 23 candidate source spans totalling 11,619
raw bytes. A span starts at the named declaration and ends at
the next recognized header or end of file. This is a first list
of declarations to extract. It includes intervening text and
omits surrounding imports and binders. The 17 affected clients
still require a complete name, instance and notation check.

After returning NativeRebid, the conditional reduction is 766,170
body bytes. Using the v11 ratio and an estimated 60,000 packed
bytes for all extracted declarations and wrappers gives an
estimated 614,886 bytes net. This estimate assumes the same
inequalities (+0 μG) and reuse of the same proofs with no new
numerical loops. The v11 name failure makes the ratio provisional.
The saving applies only to a plan that previously retained these
suppliers. It overlaps the five-provider projection. Proof closure,
the completeness of the extraction and kernel cost remain gaps.

Some apparent dependencies are namesakes. For example the term
v.rateNN in Uniform2753PacketFold needs nonnegativity of v.unit
in a product comparison. Population.rateNN in ChainLateProofEarlier
has this conclusion, while rateNN in ChainOrderedProofSchedule
bounds ratePer. Likewise, Uniform2753FromInitial supplies its own
tariffPos and the rate structure used by LateProductFastDPProof
has a plain field, unlike the four-field structure in
ChainOrderedProofExpansion. A name search alone cannot certify
the extracted import list.

### Joint signer and Reader screen on the #623 assembly

Run `python3 -IB docs/reduction/scripts/size_signer_joint_2752.py`.
The replay merges 084990a9ed with f4be0e7c7d, checks the resulting
tree 335ea9ef and loads packer d15ad81a7a. It shakes three times.
Base keeps the reduced certificate and image declarations. Length
also keeps the WITH_LENGTH roots of the shifted Reader proposal.
Alt substitutes spTop, spSuffix, spBranch, spOwner and inactive
for the four paidBase facts, leaving the other twelve roots intact.
The script checks that the listed declarations exist. The R1 pass
freezes the certificate names in all cases, so the additional roots
are internal. The v11 name failure still makes this sizing only.

For each shake, charge lost modules at their existing R4 source
and R1 body sizes. Keep Price and all nine signer roots from
signer_consumer_cuts. Remove OwnerComplete and CertificateOwnerWalk.
The full signer case also detaches the edge from CapMomentWitness
to A5FirstReturn. Holding A5FirstReturn explicitly gives the
same measured loss as leaving that edge attached. The four boot
and return imports HT3LeafReturned, IndexedBootReturned,
IndexedBootFrame and PhysicalBoot are already reachable even
in the detached base case.

The following are measured on Length. The last two columns are
bytes in the existing shake before any replacement costs.

| Signer case | Modules lost | R4 B | R1 body B |
|---|---:|---:|---:|
| Full | 470 | 2,314,677 | 1,930,707 |
| Keep first return | 178 | 906,816 | 736,297 |
| Keep A5Stopped | 181 | 909,637 | 738,458 |
| Keep S11Owner and CapWalkInit | 52 | 279,429 | 231,760 |
| Remove only OwnerComplete and detach | 383 | 1,893,630 | 1,583,404 |
| Remove only CertificateOwnerWalk and detach | 65 | 329,612 | 270,764 |

Of the 961 modules lost under the full base cut, Length restores
491 (2,236,885 R4 B, 1,870,278 R1 body B). THIN restores exactly
the same set. NoncePaidBase alone also restores this set. All other
Length roots together restore none, even with the two Alt suppliers.

* ReaderPaidCylinder restores 407 modules. ReaderFocusedPrepared
  returns 352 and R3uCalls returns 90, with 35 shared. ReaderPaidTrace
  and SignLogTraceReplay return none. The three upper facts use
  records from paidFocusedCalls_visits and the owner fact uses
  focusedOwnerFacts on the same calls.
* ReaderTopCylinder restores a disjoint 84 through HT3SelectedTop.
  Dropping paidBase_covers alone does not remove this dependency.
  The topHit predicate uses A5.Paid and A5.Launch, and top_common
  invokes label_eq_of_fullPass to identify the labels.

Alt removes 64 of the 95 Reader-only modules, measured at 239,991
R4 B and 181,202 R1 body B in Length. No new module is introduced.
The 491 restored signer modules belong to Base, so these are two
different effects. Only a joint change earns the second saving.

#### From body bytes to a replacement budget

Use the [matched checker measurement](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8298412446)
of 39,940,970 B for Base before the FieldSimp change. Its excess
over the gate is 6,386,538 B. Estimate packed bytes using the fixed
ratio 39,940,970 / 45,235,803 from Base. Charge the difference
in whole R1 size from Base for the Reader increment. This captures
changes to declarations and names in shared modules too.

For the five providers multiply the measured H, L, B, K, C and
shared body losses by 125, 100, 130, 130, 125 and 130 respectively,
sum, then divide by 200. For split, Warm and signer use fractions
125/200, 200/200 and 150/200 of their separate body losses.
Apply the packed ratio and round down once per group, including
the Reader increment. The estimated packed replacement costs are
2,550,000, 20,000, 600,000 and 750,000 B respectively, including
the boot split in signer. No separate paired walk credit is used.

In Length the five, split and Warm together expose 5,259 modules
and 15,717,360 R1 body B. The full signer cut adds another 470,
for 5,729 modules and 17,648,067 R1 body B. The measured intersection
is empty, with no extra loss or restoration upon combining the cuts.
The same disjointness test applies separately to Base and Alt.
It does not test imports in unwritten replacements.

As an example, the estimated gross Length reductions are 6,521,944,
860,973, 1,332,026 and 1,278,538 packed B. The estimated Reader
increment is 288,498 B. Thus the remaining estimated gap is
6,386,538 + 288,498 + 3,920,000 − 9,993,481 = 601,555 B.
Keeping A5Stopped exposes only 489,016 estimated gross signer B,
less than the assumed cost. Even the full signer loss at 100%
would yield less than the 1,880,093 gross B needed at this midpoint.

The first three numeric columns below are measured bytes. The
last two are estimated packed bytes. Positive margin denotes
room under the cap after all four estimated replacements.

| Roots | R4 | Whole R1 | Signer R1 bodies exposed | Net signer | Margin |
|---|---:|---:|---:|---:|---:|
| Base | 53,775,990 | 45,235,803 | 3,779,850 | 1,753,065 | +910,907 |
| Length | 54,169,734 | 45,562,547 | 1,930,707 | 528,538 | −601,555 |
| Alt | 53,899,728 | 45,350,396 | 3,789,645 | 1,759,551 | +816,464 |

Base omits the Reader increment and serves only as a control.
Alt has an estimated Reader increment of 101,179 B and a gap
before signer of 943,087 B. The estimated signer gross must
therefore cover 1,693,087 B before paying for other missing work.
The next table shows what remains when an Alt replacement imports
existing proofs. Exposed body bytes and counts outside Alt are
measured. Margins are estimates before paying for outside modules.

| Additional imports on Alt | Exposed signer R1 B | Outside Alt | Margin B |
|---|---:|---:|---:|
| A5Joint | 3,239,331 | 0 | +452,039 |
| A5Actual | 1,870,742 | 0 | −454,258 |
| A5Stopped | 1,925,264 | 0 | −418,153 |
| A5Joint, RetainedWalk, OwnerReferenceCarry and CapWalkInit | 1,660,056 | 0 | −593,777 |
| ReaderPaidCylinder | 2,488,334 | 60 | −45,281 |
| ReaderTopCylinder | 3,231,740 | 3 | +447,012 |
| ReaderFocusedPrepared | 2,669,205 | 28 | +74,494 |
| R3uCalls | 3,396,625 | 31 | +556,201 |

Returning a provider also consumes this same margin. Apply the
group weights above to the measured returned bodies, then convert
and floor the total penalty per row. On Alt this costs an estimated
842,512 B for Sweep, 1,635,418 B for Low345 and Low6 together,
or 702,088 B for Narrow. Only Narrow fits individually and leaves
114,376 B before new wiring and packer repairs.

#### Proof gaps

The estimated change is +0 μG only for proofs of the same bounds.
The comparisons keep the signer, verifier, limits and game fixed.
A split of BootProof.topCall and the returnedPC test at 0x1010
must preserve top_call_trace_with_boot, the ordered calls, miss
and hit register conclusions, and the successful seed prefix.
The replacement needs its own length bound, retry memory facts,
progress for every owner edge, capped rows, actual cover and the
installed issue proof. None follows from a PC test alone. Reusing
the old price proof through A5FirstReturn forfeits most of the
Length reduction. A common trace proof with projections may reduce
repeated kernel work. Elaboration, time and peak memory are gaps.

Alt is only a supplier test for the proposed empty rows. There is
a separate mathematical gap. Inactive lists can remove opportunities
from the Reader record while the installed score still counts
physical failures. The scalar comparison C(p) ≤ R for the empty
mask must be proved for that same score. The paidBase comparison
does not establish it. The budget below the gate, if any, must also
cover that proof, the replacement row definitions and final wiring.
No Alt credit is available on the current proof.

### Actual cover, retry and issuance

Run `python3 -IB docs/reduction/scripts/size_signer_retry_2752.py`
on the same three pins. This uses the Alt shake above. Each output
row gives the label, number of signer modules restored, restored
R4 bytes, restored R1 body bytes, remaining exposed R1 body bytes
and estimated margin in packed bytes. The last column uses the
same 75% and price ratio, less 1,693,087 B. All other numeric
columns are measured by traversing the indicated imports.

The long chain from installedActualCover runs from A5Actual through
A5SignFull, A5SignPick, A5SimClose, A5WalkCover, A5FirstReturn,
A5Cover, A5Stopped, A5Retry, A5Fuel and A5Edge to A5Selected.
Of the measured 1,918,903 B restored by A5Actual, 1,852,511 are
already restored by A5Selected. Replacing just the final cover
argument could therefore remove at most 66,392 R1 body B if that
supplier stays. RetainedBankSelected imports it independently.
StageLocations and TargetTail individually restore zero, so
installedStages in A5Tail is a candidate for separate reuse.

#### A common proof for retries

There is a potential way to reuse the successful and failed cases
of one launch. Keep the statement of launchVisitFrom in A5Selected.
For the actual launch and the very same stage program it supplies
Reached, ComparedVisit at 2,794,000,000 and BankFrom the old state
on each failure. The constants here are read directly from the
theorem statements. RetainedBankSelected.selectedKept already uses
physicalLaunchGoal and this result to carry the bank from the tree
via the old state. PaidKept.issuePath also uses the failure case
to provide the counts, agreement and preserved bank to retryIssued.

For actual cover, the existing Returned.initialKept in
RetainedBankStopped gives an exit link from tailEntry with allowance
4,416,150,000, the empty ScanKept at indices zero and PaidProgressKept.
In the proof of Returned.stops, use initialKept instead of initialB.
If the stopped test fails, the same Boolean conversion gives Issues.
Apply issueFuelKept to tailLoaded, the paid progress, the scan and
these Issues. This gives success at reserve 0 0. Compose the exit
link using reserve_room and contradict the hypothesized missing output
as in Returned.stops. The resulting statement can be passed through
actualCoverOfReturned once a return is supplied for every successful
root evaluation. This is a proposed proof, with elaboration open.

The distinction between ScanAt and ScanKept matters. The unbanked
SelectedPaths quantifies over every ScanAt. The available selectedKept
requires the additional bank invariant. Projecting its result cannot
supply this stronger premise on arbitrary inputs. Keep the bank
through the skip, failure and reentry cases. The existing retained
proofs also import the banked A5 versions. In particular, redirecting
A5Cover directly to RetainedBankStopped without moving declarations
would keep A5Stopped. The estimates below retain those imports and
give no separate credit for rewriting the fuel proof.

#### Import budget for the proposed proof

In every row replace A5Selected, preserving its six imports other
than RingReadSeek and A5Induction. This includes A5Startup and hence
the existing pricedReturn, jointHit and boot facts. The outer row
also holds A5Tail, RetainedIssueBoot, RetainedBankStopped and S11Outer.
This tests the top-level hit and miss proofs together with both boot
interfaces. The first numeric column is measured on Alt. The second
is estimated before paying for any missing scalar or wiring work.

| Additional roots beyond outer | Restored R1 B | Margin B |
|---|---:|---:|
| None | 668,533 | +373,753 |
| RingReadSeek | 1,502,247 | −178,343 |
| A5Induction | 1,822,617 | −390,496 |
| Both | 1,923,834 | −457,524 |
| S11Installed | 1,925,498 | −458,626 |
| S11Installed and both | 2,113,494 | −583,119 |

The two excluded imports supply firstSeeksWithRows and pairedSeeks
to ownerBodyBank. They also supply firstSeeksWithRows and pairedSeeksHit
to Launch.ownerSelected in RetainedSearch. The success branch must
produce both arrival and SelectedAt. A failure comparison alone cannot
do this. The row retaining S11Installed without the two seek proofs
thus has an additional gap even though it already exceeds the budget.

S11Complete.completeOfCappedRows consumes issue and capped rows
separately. Blocking RetainedPayment models a replacement for the
payment proof used by RetainedIssue.loopKept. Blocking RetainedAtHit
instead keeps more of the existing issuance chain. These tests hold
the outer roots and S11Complete. The remaining three rows each
add the indicated requirement to the payment case.

| Replacement boundary | Restored R1 B, measured | Margin B, estimated |
|---|---:|---:|
| RetainedIssue | 833,073 | +264,792 |
| RetainedPayment | 836,205 | +262,718 |
| RetainedAtHit | 944,365 | +191,093 |
| ReaderMenuStart | 1,463,853 | −152,918 |
| No additional replacement | 2,089,820 | −567,442 |
| Payment with S11Owner | 1,309,896 | −50,966 |
| Payment with CapWalkInit | 1,884,999 | −431,807 |
| Payment with both | 2,161,792 | −615,102 |

The payment boundary leaves only an estimated 262,718 B beyond
the assumed signer allowance. A viable version would need one
replacement proving both launchVisitFrom and the successful issuance
path, plus new capped rows and walk initialization without their
old suppliers. ReaderMenuStart supplies OwnerView.rowsStart to
OwnerView.writeTable. Live.Hit.selected in RetainedSearch needs
that table even if JoinedHit is omitted. The expensive payment
path therefore cannot be removed by dropping JoinedHit alone.

All these proofs, the consistency of the new imports, and the cost
of checking the common trace are gaps. The estimate assumes +0 μG
with exactly the existing physical and probabilistic bounds.

#### How much of the capped-row conversion fits?

The rows and walk probes in the same retry replay start from
the RetainedPayment replacement with S11Complete. The 836,205
restored R1 body B in that case are included in both measured
columns. Each margin is estimated as above. The final pair of
columns also keeps CapWalkInit.

| Existing row supplier | Restored R1 B | Margin B | With walk R1 B | Margin B |
|---|---:|---:|---:|---:|
| None | 836,205 | +262,718 | 1,884,999 | −431,807 |
| InstalledRows | 877,176 | +235,587 | 1,901,142 | −442,497 |
| InstalledOwner | 1,008,071 | +148,906 | 1,937,688 | −466,698 |
| InstalledOwner and UpperNumber | 1,039,914 | +127,820 | 1,969,531 | −487,785 |
| InstalledMachine | 1,063,265 | +112,356 | 1,992,458 | −502,967 |
| UpperExecution | 1,305,835 | −48,277 | 2,157,731 | −612,413 |
| S11Owner | 1,309,896 | −50,966 | 2,161,792 | −615,102 |

The marginal S11Owner and CapWalkInit sets measure 473,691 and
1,048,794 B with 196,898 B shared by inclusion and exclusion.
Keeping InstalledMachine alone shares 119,601 B with CapWalkInit.
Removing only the final walk hook cannot suffice. Even with no
row supplier added, CapWalkLive, CapChildSource and
CapChildOwnerPrepared individually leave estimated deficits of
280,642, 275,240 and 353,652 B. CapChildDebitReadback alone
restores only 8,247 measured bytes beyond the payment case.

The first interface to try is InstalledMachine.rows_of_machine.
For each covered finite domain, assignment, successful root pair
and picked place, prove OwnerAt on reaching row zero and UpperAt
on reaching each of the other three rows. MachineRows.installed
already handles the four cases. Both premises are conditional on
reach for the original assignment. Their conclusions concern
every assignment v to the local coordinates, subject to goodness
and no overflow. Neither follows from one installed trace.

For the owner, fix a width in the declared set {16, 32, 64},
a load and a carry before v is chosen. Supply ReadyOrder on the
masked hash for the response and owner start in OwnerAt. Its
works proof uses prepared_loss and response_mask. For an upper
row, fix the load and the carry function of the nondraw coordinates
before v. Supply HTReady on the resulting tree order. UpperAt.works
uses the existing model events and HTReady.loss. This keeps the
loss comparison and the event estimates unchanged. It still needs
a proof relating the local queries to the physical order across
all v. This is a gap even if common launch and payment are available.

Going one step lower to InstalledOwner plus UpperNumber frees
only 15,464 estimated packed B relative to InstalledMachine.
It requires a separate upper Works proof. In particular the
no-loss condition in Works with the declared bound 14 must
rule out localFailure under the modified hash against the same
reference. Going higher to the old upper proof instead exceeds
the allowance. Replacing just CapRowBoot under S11Owner leaves
an estimated 6,509 B. Retaining the rest would still require
row_prepared_of_ready, which uses both ordinary and top reentry.
Replacing UpperReplay instead leaves an estimated 37,688 B
and requires a new fixed_inputs and raw_agree path. These
substitutions overlap and are alternative estimates. No savings
are booked for them or for the two unproved machine premises.

### Calibrating the v11 midpoint within each helper file

Run `python3 -IB docs/reduction/scripts/size_signer_packs_2752.py`.
The source and packer pins are the same as in the joint signer
screen. The script keeps the Alt declarations live and freezes
only the same certificate symbols as in the R1 screen. It observes
the membership of each pack returned by make_plan. The subsequent
ordering changes positions within each file. It does not move a
member into a different file. The script charges the final size of
each P file after R6. This is a sizing diagnostic with the known
v11 renaming gap.

The pinned check_submission.py from SizeCombined2752 (SHA-256
421e7333407b8298d80257d354b3d0c5b26474ee303134e71e1fc2048842636f)
measured **40,026,757 B and 565 entries**. Its only reported error
was exceeding the size cap. The measured increase over v11 Base is
85,787 B, against the earlier estimate of 101,179. This is still
the pre-FieldSimp assembly on 335ea9ef.

There are 562 measured helper files holding 40,025,551 B plus
1,206 B outside them. Their 14,431 member bodies total 44,301,611 B
at the packer input. This differs slightly from the R1 screen,
which strips the headers without the packer's special renaming
of external and externalMass. For each cut the replay reports
module count, measured input bytes, final bytes of whole files,
final bytes of mixed files, the estimated share and the old
uniform estimate on the same input. A mixed file includes members
both inside and outside the cut. Its bytes cannot be assigned
entirely to the cut. Allocate them in proportion to input body
lengths within that file. Keep exact fractions until display.

| Cut | Estimated within files B | Estimated uniform B |
|---|---:|---:|
| H | 1,192,497 | 1,149,845 |
| L | 4,890,152 | 4,545,353 |
| B | 1,326,839 | 1,504,045 |
| K | 1,135,514 | 1,085,756 |
| C | 1,100,529 | 1,069,599 |
| Shared | 1,709,442 | 1,813,266 |
| Front | 1,372,172 | 1,377,248 |
| Warm | 1,287,579 | 1,332,026 |
| Full signer | 3,440,391 | 3,346,068 |
| Payment case | 2,643,056 | 2,607,741 |
| InstalledMachine case | 2,427,049 | 2,407,258 |
| S11Owner case | 2,205,366 | 2,189,495 |

The last four are alternatives. Multiply the first eight amounts
by the same removal fractions as before, add 75% of one signer
amount, and round the gross sum down. Subtract 3,920,000 B of
estimated replacements and the measured package excess of
6,472,325 B. Estimated margins are +923,041 B for full signer,
+325,040 for payment, +163,035 for InstalledMachine and −3,228
for S11Owner. These figures supersede no actual replacement
measurements. Reordering groups after a change can alter scope
sharing and names. The L adjustment alone exceeds the estimated
machine margin. The scalar, row, walk and packer gaps still apply.
