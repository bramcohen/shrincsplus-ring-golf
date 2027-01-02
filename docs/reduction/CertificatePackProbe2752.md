# Reduced certificate package probe

**Measured result for RT-01.** The pinned venue checker rejected the
tracked conditional root for size. The emitted tree was **54,094,981
bytes**, exceeding the 33,554,432-byte limit by **20,540,549 bytes**.
The checker reported 682 entries and only the total-size error. A
separate recursive filesystem count found 681 files and one directory.
The largest file was `ShrincsGolfCandidate/ReaderPack41E029.lean`,
2,095,740 bytes. Both the entry count and individual file sizes fit.

## Scope and reproduction

Use source revision `e14a14b9617168f9055f850be9b8a6d0be7b5c2f` of
`g6m42/cert-asm` and packer revision
`17953096b66545ace60eec520c5f2be8699db627` on main. Set
`SOURCE` to the source checkout, `OUTPUT` to an empty scratch directory
and `VENUE` to the shrincs.golf checkout at the repository pin
`1803805f94703c83f68110b5fda3eb326ce41557`. From the packer checkout run

```sh
python3 -IB tools/pack2752.py --mode s2 --src-dir "$SOURCE/src" \
  --roots Uniform2752CertificateReduced --root-decls certificate_reduced \
  --venue-cert-decl Uniform2752Certificate2752.certificate_reduced \
  --emit-venue --out-dir "$OUTPUT/venue" --summary-json "$OUTPUT/summary.json"
python3 -EB "$VENUE/verifier/check_submission.py" "$OUTPUT/venue"
```

The checker exited with status 1. The SHA-256 of `check_submission.py`
was `421e7333407b8298d80257d354b3d0c5b26474ee303134e71e1fc2048842636f`.
The same file at the rules pin in [PackageLimits2752](PackageLimits2752.md)
had identical bytes. The packer's reported tree SHA-256 was
`9dc0eaf4aa0f31ee3cb24aefcbf6da6ea29f713d140c7d34065dd1ea61812774`.

| Stage | Measured bytes | Measurement |
|---|---:|---|
| Raw local closure with vendored sources | 77,253,383 | tools/build.py --source-size Uniform2752CertificateReduced |
| Raw pack input | 77,223,196 | summary, raw |
| After declaration pruning | 66,986,445 | summary, R4 |
| After literal encoding | 64,709,047 | summary, R3 |
| After syntax compression | 56,641,935 | summary, R1 |
| Emitted submission | 54,094,981 | summary, R2 and venue checker |

## Limits of the measurement

The raw reports differ by seven vendored modules. The ten exclusions
in [the recovery note](CertificateTableRecovery2752.md) were absent.
The declaration pruner's `forward_imports` returns an empty list for
an unknown local module. For example, the staged PerWidth16 source
retained Days and dropped Quote16. A clean import scan of the packed
tree consequently cannot demonstrate that the original source closure
is complete. The supplied theorem also still takes premises. This
diagnostic does not establish a usable certificate or a size bound for
a completed proof.

## Source word audit at the second pin

RT-07 fails the requested zero-occurrence test. At
`f5328f200109d406328979ffe21162f155175307` on `g6m42/cert-asm`,
a recursive walk from `Uniform2752CertificateReduced` following
`tools/build.py`'s `header_imports` found 15,442 local Lean files
totalling 77,253,709 bytes. The path set including missing imports
matched the first probe. Ten excluded sources are still unavailable
and are outside this count. External dependencies were not scanned.

Measured by case-sensitive Python regex search over each full UTF-8
source using the pattern below, including comments and strings, there
were 83 matches in 54 files. The location list counts repeated matches
on the same line separately.

```text
\b(sorry|admit|native_decide|bv_decide|implemented_by|axiom|elab|macro|syntax)\b
```

Source inspection found 26 elaborator commands, 14 macro declarations
and three implementation attributes. All three attributes are in
`Alias29RvTactic`. The 14 occurrences of `sorry` and one of `syntax`
were in comments. Of the 25 occurrences of `admit`, three were prose,
three named or used the TrioEarlyStart theorem, 17 named or used the
GuardSplit definition and two referred to a LateProductSlots binder.
There were zero whole-word matches for `native_decide`, `bv_decide`
or `axiom`. These are lexical findings. They do not establish which
declarations survive packing or which axioms the certificate uses.

| Word | Source module | Lines |
|---|---|---|
| `admit` | `InputLayout2752` | 7 |
| `admit` | `JoinLabelWords` | 104 |
| `admit` | `SignPackCall` | 96 |
| `admit` | `TrioEarlyBook` | 59 |
| `admit` | `TrioEarlyStart` | 75, 114 |
| `admit` | `Uniform2754ChainOrderedProofGuardSplit` | 27, 34, 37, 39, 75, 82, 83, 85, 89, 98, 99, 99, 113, 113, 138, 165, 173 |
| `admit` | `Uniform2754LateProductSlots` | 99, 105 |
| `elab` | `Alias29Host` | 105 |
| `elab` | `Alias29RvTactic` | 36, 93, 103, 125 |
| `elab` | `Uniform2754ChainRadiusProofJointBias22` | 72 |
| `elab` | `Uniform2754ChainRadiusProofJointExpanded22` | 57 |
| `elab` | `Uniform2754ChainRadiusProofJointHighRear22` | 59 |
| `elab` | `Uniform2754ChainRadiusProofJointHighSample22` | 12 |
| `elab` | `Uniform2754ChainRadiusProofJointMany22` | 28 |
| `elab` | `Uniform2754ChainRadiusProofJointMixedBatch22` | 37 |
| `elab` | `Uniform2754ChainRadiusProofJointMixedMini22` | 31 |
| `elab` | `Uniform2754ChainRadiusProofJointPropose22` | 95 |
| `elab` | `Uniform2754ChainRadiusProofJointRapid22` | 31 |
| `elab` | `Uniform2754ChainRadiusProofJointSolo22` | 22 |
| `elab` | `Uniform2754ChainRadiusProofJointSplit22` | 65 |
| `elab` | `Uniform2754ChainWarmProofTraceGenerate` | 123, 126 |
| `elab` | `Uniform2754ChainWarmProofTracePacketCached` | 9 |
| `elab` | `Uniform2754ChainWarmProofTraceQuote` | 48, 53 |
| `elab` | `Uniform2754ChainWarmProofTraceStreamFast` | 39 |
| `elab` | `Uniform2754ChainWarmProofTraceStreamProposal` | 79 |
| `elab` | `Uniform2754ChainWarmProofTraceWildCore` | 29 |
| `elab` | `Uniform2754ChainWarmProofTraceWildReuse` | 12 |
| `elab` | `Uniform2754Host` | 105 |
| `implemented_by` | `Alias29RvTactic` | 17, 20, 90 |
| `macro` | `Alias29PreBlocks` | 50 |
| `macro` | `Alias29PreTools` | 39 |
| `macro` | `Alias29RingPut` | 12 |
| `macro` | `Alias29SrBatch` | 344 |
| `macro` | `Alias29SrBatchUBlk` | 24 |
| `macro` | `Alias29SrSort` | 315 |
| `macro` | `Alias29TreeLeafBase` | 88 |
| `macro` | `Alias29TreePoly` | 70, 71 |
| `macro` | `Alias29TreeSparseTools` | 167 |
| `macro` | `Alias29TreeStep` | 9, 13, 21 |
| `macro` | `SignPackSplit` | 79 |
| `sorry` | `Uniform2754ChainLateProofDefs` | 14 |
| `sorry` | `Uniform2754ChainRepairPhysicalPiece` | 12 |
| `sorry` | `Uniform2754HighSourceTurnExact` | 3 |
| `sorry` | `Uniform2754LateAliveProfile` | 20 |
| `sorry` | `Uniform2754LateAliveRecord` | 23 |
| `sorry` | `Uniform2754LateRowParts` | 23 |
| `sorry` | `Uniform2754LateSurvivalCensusPattern` | 15 |
| `sorry` | `Uniform2754LateSurvivalCost` | 16 |
| `sorry` | `Uniform2754LateSurvivalPattern` | 22 |
| `sorry` | `Uniform2754LateSurvivalState` | 19 |
| `sorry` | `Uniform2754LateSurvivalStep` | 36 |
| `sorry` | `Uniform2754LightMaskList` | 9 |
| `sorry` | `Uniform2754LightSleepyPascal` | 8 |
| `sorry` | `VerifierAnswerEq` | 13 |
| `syntax` | `TrioSuffix` | 50 |
