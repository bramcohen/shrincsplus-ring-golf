# Main source scan for custom Lean commands

| ID | Stage | Owner | Evidence | μG | Source bytes | Seconds |
|---|---|---|---|---|---:|---|
| 11.10 | 2 | astra-w17 | 1c37db3f2, 92 custom commands in 69 files | unmeasured | 430710 | unmeasured |

The bytes count whole affected files once. Reachability from the final entry
point and the cost of replacing commands remain unmeasured. This scan covers
all 23,533 Lean files under `src` on 1c37db3f2295bb15074ce1b23556db22157264b1.

The project scanner reported 164 lines in 97 files. I classified the hits by
command and cross-checked line numbers with a separate search anchored at
the start of declarations including local commands. There are 53 `elab`
commands in 40 files and 39 `macro` commands in 30 files. ThirdBank has both.
There are no `syntax` or `initialize` declarations. The other actual commands
are four `#eval`, seven `unsafe` and three `implemented_by` attributes.
The remaining 58 matches are substrings of identifiers.

To reproduce, use the project leanscan.py with SHA256
`579ce5dd20b7435a35a3c794183d4bad462f3fcac4cb9162968550b06469c09f`.
Set SCAN to that file and run from the repository root.

```sh
find src -type f -name '*.lean' -print0 | xargs -0 -n 600 python3 -I -B "$SCAN" 2>hits
LC_ALL=C sort hits | shasum -a 256
```

Expected SHA256 of sorted diagnostics is
`8c943cfed417cb112dda3662405966814f583c910d92442fedb1f784d722ba98`.

## Evidence by source location

Paths are relative to `src` and omit the suffix `.lean`. The last three groups
record every substring match excluded from the command counts.

### `elab` (53 lines)

- `Alias29Host` line 105
- `Alias29RvTactic` lines 36, 93, 103, 125
- `Uniform2754ChainLateProofGenerate` line 51
- `Uniform2754ChainOrderedProofNativePageLiteral` line 4
- `Uniform2754ChainOrderedProofNativeShell` lines 46, 47, 48, 49
- `Uniform2754ChainOrderedProofNativeThirdBank` line 17
- `Uniform2754ChainPrefixProofPropose` line 91
- `Uniform2754ChainPrefixProofThirdPropose` line 27
- `Uniform2754ChainRadiusProofJointBias22` line 72
- `Uniform2754ChainRadiusProofJointExpanded22` line 57
- `Uniform2754ChainRadiusProofJointHighRear22` line 59
- `Uniform2754ChainRadiusProofJointHighSample22` line 12
- `Uniform2754ChainRadiusProofJointMany22` line 28
- `Uniform2754ChainRadiusProofJointMixedBatch22` line 37
- `Uniform2754ChainRadiusProofJointMixedMini22` line 31
- `Uniform2754ChainRadiusProofJointPropose22` line 95
- `Uniform2754ChainRadiusProofJointRapid22` line 31
- `Uniform2754ChainRadiusProofJointSolo22` line 22
- `Uniform2754ChainRadiusProofJointSplit22` line 65
- `Uniform2754ChainStorePack` lines 83, 87
- `Uniform2754ChainWarmProofTraceGenerate` lines 123, 126
- `Uniform2754ChainWarmProofTraceLagCache` line 25
- `Uniform2754ChainWarmProofTraceLagHornerData` lines 52, 56
- `Uniform2754ChainWarmProofTraceLagTri` line 25
- `Uniform2754ChainWarmProofTracePacketCached` line 9
- `Uniform2754ChainWarmProofTraceQuote` lines 48, 53
- `Uniform2754ChainWarmProofTraceStreamFast` line 39
- `Uniform2754ChainWarmProofTraceStreamProposal` line 79
- `Uniform2754ChainWarmProofTraceWildCore` line 29
- `Uniform2754ChainWarmProofTraceWildReuse` line 12
- `Uniform2754Host` line 105
- `Uniform2754IncompleteEntryEval` lines 153, 172
- `Uniform2754IncompleteSeedForm` lines 501, 517
- `Uniform2754IncompleteSolveCert` line 276
- `Uniform2754IncompleteTopEval` line 708
- `Uniform2754IncompleteWordCert` lines 99, 118
- `Uniform2754IncompleteWordRound` line 131
- `Uniform2754IncompleteWordSum` line 106
- `Uniform2754LateProductWideNat` line 15
- `Uniform2754WarmNumerals` line 9

### `macro` (39 lines)

- `Alias29PreBlocks` line 50
- `Alias29PreTools` line 39
- `Alias29RingPut` line 12
- `Alias29SrBatch` line 344
- `Alias29SrBatchUBlk` line 24
- `Alias29SrSort` line 315
- `Alias29TreeLeafBase` line 88
- `Alias29TreePoly` lines 70, 71
- `Alias29TreeSparseTools` line 167
- `Alias29TreeStep` lines 9, 13, 21
- `SignPackSplit` line 79
- `Uniform2752LightWarmTerminal` line 42
- `Uniform2754ChainOrderedProofNativeAfterSheet` line 27
- `Uniform2754ChainOrderedProofNativeAtom` line 31
- `Uniform2754ChainOrderedProofNativeCapsule` lines 30, 42
- `Uniform2754ChainOrderedProofNativeFrame` lines 32, 34
- `Uniform2754ChainOrderedProofNativeFrozen` line 51
- `Uniform2754ChainOrderedProofNativeHeadBank` line 21
- `Uniform2754ChainOrderedProofNativeHeadRoll` lines 50, 54
- `Uniform2754ChainOrderedProofNativeLines8` line 19
- `Uniform2754ChainOrderedProofNativePackedBook` line 75
- `Uniform2754ChainOrderedProofNativePaged` line 5
- `Uniform2754ChainOrderedProofNativePoolSeries` line 5
- `Uniform2754ChainOrderedProofNativePoolSlices` line 55
- `Uniform2754ChainOrderedProofNativeReverse` line 52
- `Uniform2754ChainOrderedProofNativeThirdBank` lines 96, 98
- `Uniform2754LightFittedBase` line 11
- `Uniform2754LightStreamFlight` lines 15, 26
- `Uniform2754LightWarmPlan` lines 17, 22
- `Uniform2754LightWarmTerminal` line 44

### `#eval` (4 lines)

- `Uniform2754ChainRadiusProofJointHighSample22` line 17
- `Uniform2754ChainRadiusProofJointMany22` lines 35, 36
- `Uniform2754ChainRadiusProofJointMixedMini22` line 37

### `unsafe` (7 lines)

- `Alias29RvTactic` lines 15, 19, 48, 62, 69, 76, 88

### `implemented_by` (3 lines)

- `Alias29RvTactic` lines 17, 20, 90

### `external` (39 lines)

- `Alias29ColumnAudit` lines 38, 40
- `Alias29ColumnAverage` line 35
- `Alias29ColumnGame` lines 36, 56, 62, 83
- `Alias29ColumnSecurity` lines 46, 75
- `CreditAudit` lines 17, 20
- `History` lines 183, 194
- `PrepaidD` lines 11, 14, 15
- `Uniform2754ChainThreeExternal` lines 73, 77, 80, 84
- `Uniform2754ChainThreePacked` lines 178, 179
- `Uniform2754LightScreenBridge` lines 35, 42, 65
- `Uniform2754LightScreenStake` lines 46, 49
- `Uniform2754TransportBottom` lines 109, 118
- `Uniform2754TransportBottomConditioned` lines 21, 22
- `Uniform2754TransportBottomDriverJoinData` line 76
- `Uniform2754TransportBottomDriverMiddleFee` lines 34, 59
- `Uniform2754TransportBottomDriverShared` lines 30, 52
- `Uniform2754TransportBottomSelectors` line 69
- `Uniform2754TransportExternalLaw` lines 19, 53

### `initialized` (14 lines)

- `LowerLeafSibling` line 34
- `SignRouteTree` lines 56, 130, 147
- `Uniform2752JoinBilled` lines 43, 62
- `Uniform2752JoinCleanFull` lines 39, 98
- `Uniform2752JoinDrainStart` line 56
- `Uniform2752JoinFull` lines 37, 95
- `Uniform2752JoinMetered` line 72
- `Uniform2752JoinReservePiece` line 57
- `Uniform2752JoinStartup` line 72

### `relab` (5 lines)

- `ShrincsGolfCandidate/Bgs4/Ext2899/AdaptivePoissonDom` lines 729, 732, 748, 754, 758

## Historical inputs outside main

The additional recovered Radius inputs had three custom commands across
17,119 bytes. These are separate from the main counts above.

- `Uniform2754ChainRadiusProofJointFrontAll22` blob `f96718c4e0998958200d840b10d85a784c912384` line 30 defined `allFront22`.
- `Uniform2754ChainRadiusProofJointSpecial22` blob `d75642250b72d800c17453e4a485a0cb8a9d5d96` lines 83 and 85 defined `isolatedWord` and `isolatedWords`.

At ddc0c08df48441a28386bf4645e1d006e87db718 the scan of the 72 port
files has zero hits. The replacements use Mathlib's `eval%` to propose
values. The original `compute` is partial. The obligations compare the
proposed literals with the payment functions. The source contains 23
`firstGuard` checks and 112 `bill10` or `bill11` checks with `decide +kernel`.
These are source checks. Queue validation is separate.

For the outstanding historical `SignLogRetainedOrder2752` lookup, the
scanner found zero hits in each of the following versions. Match by blob
before counting one of them toward a particular closure.

| Commit | Blob | Bytes |
|---|---|---:|
| af8e2d3d9 | 16814fc3daabbbeb8d71ed70503e45e582c8766e | 9714 |
| ee1e4466a | 396ad5139aa1e54be784005067cff955c3f61148 | 9364 |
| b82cd6f54 | 2ae5d54dde9c1c254e3f8d0ee7a8056b946be6c5 | 9310 |
