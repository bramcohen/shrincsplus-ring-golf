# Full low21 Pack41 scanner findings

W21.211, generator 0f2254cbff. There are 77 scanner hits in 36 files.
Each flagged line matches the original member source line. None is
from local notation. The pilot has zero hits.

| Flag | Lines | Interpretation |
|---|---:|---|
| extern | 21 | Identifier substrings including externalSearch, independent_external and external |
| elab | 29 | 24 elaborator commands and 5 occurrences in relab expressions in E112 |
| macro | 13 | Tactic macro definitions |
| syntax | 0 | No matches |
| other | 14 | 7 unsafe definitions and 3 implemented_by attributes in E061, 4 sample #eval commands in E234, E275 and E357 |

The 28 flagged parser providers overlap the 27 providers in the
syntax23 audit in 26 modules. Alias29RingPut and Alias29SrBatchUBlk
are additional providers here. Neither belonged to the syntax23
closure. Alias29SrShared, the remaining prior provider, has scoped
notation and no scanner hit. All 28 flagged providers occupy singleton
entries. The 26 identifier matches occur in eight other entries.
A decision on the existing parser code and the other commands is
needed before authorizing full-tree validation.

## File and line mapping

Prefix every entry with ReaderPack41 and append .lean. Source names
are Lean module names. Replace dots with directory separators and
append .lean. Line numbers are one-based. The final three categories
outside extern, elab, macro and syntax are listed individually.

| Flag | Entry | Packed lines | Original module | Original lines |
|---|---|---|---|---|
| #eval | E234 | 37 | Uniform2754ChainRadiusProofJointMixedMini22 | 37 |
| #eval | E275 | 35,36 | Uniform2754ChainRadiusProofJointMany22 | 35,36 |
| #eval | E357 | 17 | Uniform2754ChainRadiusProofJointHighSample22 | 17 |
| elab | E058 | 123,126 | Uniform2754ChainWarmProofTraceGenerate | 123,126 |
| elab | E059 | 95 | Uniform2754ChainRadiusProofJointPropose22 | 95 |
| elab | E061 | 36,93,103,125 | Alias29RvTactic | 36,93,103,125 |
| elab | E097 | 57 | Uniform2754ChainRadiusProofJointExpanded22 | 57 |
| elab | E098 | 30 | Uniform2754ChainRadiusProofJointFrontAll22 | 30 |
| elab | E099 | 83,85 | Uniform2754ChainRadiusProofJointSpecial22 | 83,85 |
| elab | E112 | 729,732,748,754,758 | ShrincsGolfCandidate.Bgs4.Ext2899.AdaptivePoissonDom | 729,732,748,754,758 |
| elab | E128 | 72 | Uniform2754ChainRadiusProofJointBias22 | 72 |
| elab | E129 | 65 | Uniform2754ChainRadiusProofJointSplit22 | 65 |
| elab | E135 | 48,53 | Uniform2754ChainWarmProofTraceQuote | 48,53 |
| elab | E137 | 22 | Uniform2754ChainRadiusProofJointSolo22 | 22 |
| elab | E165 | 105 | Alias29Host | 105 |
| elab | E233 | 59 | Uniform2754ChainRadiusProofJointHighRear22 | 59 |
| elab | E234 | 31 | Uniform2754ChainRadiusProofJointMixedMini22 | 31 |
| elab | E258 | 37 | Uniform2754ChainRadiusProofJointMixedBatch22 | 37 |
| elab | E275 | 28 | Uniform2754ChainRadiusProofJointMany22 | 28 |
| elab | E277 | 31 | Uniform2754ChainRadiusProofJointRapid22 | 31 |
| elab | E357 | 12 | Uniform2754ChainRadiusProofJointHighSample22 | 12 |
| elab | E628 | 105 | Uniform2754Host | 105 |
| extern | E223 | 4916,4925 | Uniform2754TransportBottom | 109,118 |
| extern | E223 | 5143 | Uniform2754TransportBottomSelectors | 69 |
| extern | E223 | 4454,4488 | Uniform2754TransportExternalLaw | 19,53 |
| extern | E252 | 100,101 | Uniform2754TransportBottomConditioned | 21,22 |
| extern | E582 | 381,401,407,428 | Alias29ColumnGame | 36,56,62,83 |
| extern | E587 | 2382,2384 | Alias29ColumnAudit | 38,40 |
| extern | E587 | 47,76 | Alias29ColumnSecurity | 46,75 |
| extern | E597 | 1242 | Alias29ColumnAverage | 35 |
| extern | E610 | 3203 | Uniform2754TransportBottomDriverJoinData | 76 |
| extern | E610 | 3079,3101 | Uniform2754TransportBottomDriverShared | 30,52 |
| extern | E626 | 2361,2386 | Uniform2754TransportBottomDriverMiddleFee | 34,59 |
| implemented_by | E061 | 17,20,90 | Alias29RvTactic | 17,20,90 |
| macro | E278 | 9,13,21 | Alias29TreeStep | 9,13,21 |
| macro | E358 | 70,71 | Alias29TreePoly | 70,71 |
| macro | E385 | 315 | Alias29SrSort | 315 |
| macro | E386 | 88 | Alias29TreeLeafBase | 88 |
| macro | E412 | 167 | Alias29TreeSparseTools | 167 |
| macro | E427 | 50 | Alias29PreBlocks | 50 |
| macro | E437 | 344 | Alias29SrBatch | 344 |
| macro | E438 | 39 | Alias29PreTools | 39 |
| macro | E463 | 12 | Alias29RingPut | 12 |
| macro | E474 | 24 | Alias29SrBatchUBlk | 24 |
| unsafe | E061 | 15,19,48,62,69,76,88 | Alias29RvTactic | 15,19,48,62,69,76,88 |
