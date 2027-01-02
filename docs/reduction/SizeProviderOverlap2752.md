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
