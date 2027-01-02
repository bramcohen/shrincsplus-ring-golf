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
