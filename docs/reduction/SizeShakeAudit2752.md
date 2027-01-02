# Declaration pruning on the reduced certificate

RS-03 uses the tracked conditional certificate and image roots at
`f5328f200109d406328979ffe21162f155175307`. To reproduce, set SOURCE
to that checkout, PACKER to main at
`17953096b66545ace60eec520c5f2be8699db627`, and OUTPUT to a fresh
scratch directory. Run from this note's checkout.

```sh
python3 -IB "$PACKER/tools/decl_shake.py" \
  --src-dir "$SOURCE/src" --roots Uniform2752CertificateReduced Images2752 \
  --root-decls certificate_reduced images2752 images2752_signature images2752_bytes \
  --out-dir "$OUTPUT/stage_r4" --json > "$OUTPUT/r4.json"
python3 -IB docs/reduction/scripts/size_shake_audit_2752.py \
  "$SOURCE/src" "$OUTPUT/stage_r4/src"
```

## What survives

**NOT SOUND** if every retained declaration must retain every user.
In `Images2752.lean`, the definition `legacy2752` survives. Its user
`legacy2752_sign` at source line 26 proves an equation about
`legacy2752.image .sign` by reflexivity and disappears. This is an
expected consequence of pruning declarations outside the roots.

**CONDITIONAL** for the opposite direction. For each original declaration
or effect block the audit tests whether its exact text occurs in the
corresponding output file. It reconstructs both import graphs, computes
transitive reachability in topological order, and tests for missing
previously reachable retained modules. It intersects tokens in surviving
blocks with removed names and qualified suffixes in the original closure,
restricting private declarations to their defining module.

This uses the packer's parser. Text containment can confuse identical
blocks. The scan cannot certify implicit elaboration dependencies,
generated names, or instance and tactic behavior. Forwarding also omits
unavailable sources. A kernel-on build with the excluded tables restored
is an open gap. No new savings should be subtracted from S2 for R4.

## RT-06 pack and rankings

Measured on the source and packer pins above. Repeat the RT-01 command
below with SOURCE set to RT-06 and OUTPUT a fresh directory. VENUE is
the shrincs.golf checkout at `1803805f94703c83f68110b5fda3eb326ce41557`.

```sh
python3 -IB "$PACKER/tools/pack2752.py" --mode s2 --src-dir "$SOURCE/src" \
  --roots Uniform2752CertificateReduced --root-decls certificate_reduced \
  --venue-cert-decl Uniform2752Certificate2752.certificate_reduced \
  --emit-venue --out-dir "$OUTPUT/venue" --summary-json "$OUTPUT/summary.json"
python3 -EB "$VENUE/verifier/check_submission.py" "$OUTPUT/venue"
```

Measured by the packer, the raw 77,223,522 B became 66,986,747 B at
R4, 64,709,349 B at R3, 56,642,172 B at R1 and **54,095,218 B** at R2.
The emitted tree SHA-256 was
`70bdd0f99d68eededabe26e55b1fcfc3c2114e813a293c939b49ad7e30c22bdc`.
The checker exited 1 with 682 entries and a single error, total size
over 32 MiB by **20,540,786 B**. This diagnostic pack enables
`debug.skipKernelTC`. The gate failure precedes kernel verification.

Rankings measured by sorting file lengths in bytes on the raw import
walk and in the emitted venue tree separately. R1 is the size of the
same raw module just before merging, captured from stage_r1 during
packing. The last two columns are an independent ranking of merged
files under ShrincsGolfCandidate. All names omit the .lean extension.

| Raw module | Raw B | R1 B | Emitted pack | Packed B |
|---|---:|---:|---|---:|
| LateDirectTables | 994,193 | 649,297 | ReaderPack41E029 | 2,095,740 |
| Uniform2754ChainRadiusProofJointLate22x3Big | 535,786 | 533,127 | ReaderPack41E141 | 1,816,168 |
| Uniform2754ChainRadiusProofJointLate22x2Big | 535,316 | 532,657 | ReaderPack41E049 | 1,760,736 |
| Uniform2752LateExactPrefixAll | 327,311 | 277,931 | ReaderPack41E572 | 1,131,613 |
| Uniform2754ChainRadiusProofJointLate22x3Small | 308,226 | 305,845 | ReaderPack41E544 | 861,813 |
| Uniform2754ChainRadiusProofJointLate22x2Small | 307,764 | 305,383 | ReaderPack41E008 | 762,175 |
| Uniform2754LateProductEndData | 271,906 | 174,417 | ReaderPack41E600 | 557,336 |
| Uniform2754PairedLowProfile28B9 | 233,634 | 156,695 | ReaderPack41E647 | 450,793 |
| Uniform2754PairedLowProfile28B7 | 233,243 | 156,343 | ReaderPack41E163 | 406,520 |
| LateDirectFrames28 | 173,925 | 113,404 | ReaderPack41E105 | 391,768 |
| Uniform2752RetainedRankPacking | 170,334 | 143,934 | ReaderPack41E012 | 378,638 |
| Uniform2752FinalPProductPairsV2 | 169,344 | 139,861 | ReaderPack41E208 | 346,715 |
| LateDirectFrames27 | 168,679 | 110,069 | ReaderPack41E317 | 341,257 |
| Uniform2754RimArithmeticEndExact78Closed2752 | 165,167 | 121,836 | ReaderPack41E417 | 335,450 |
| LateDirectFrames26 | 164,930 | 107,556 | ReaderPack41E220 | 315,164 |
| LateDirectFrames25 | 160,094 | 104,534 | ReaderPack41E570 | 313,914 |
| LateDirectFrames24 | 155,335 | 101,445 | ReaderPack41E507 | 307,424 |
| Uniform2752S1bLoad42Data | 151,090 | 148,227 | ReaderPack41E466 | 297,880 |
| LateDirectFrames23 | 150,465 | 98,400 | ReaderPack41E173 | 296,787 |
| Uniform2752S1bLoad43Data | 149,941 | 147,084 | ReaderPack41E181 | 291,220 |

## Measured pruning and deduplication

On RT-06, R4 removes **10,236,775 B**, dropping 887 of 15,435
present modules and 21,889 of 174,663 declaration/effect blocks.
The separate containment scan recovers exactly 152,774 kept blocks
and measures zero lost retained import pairs, zero private candidate
losses and zero public candidate losses. Ten unavailable imports
remain outside this comparison.

SHA-256 grouping of the R4 files finds 1,510 duplicate bytes.
Run `python3 -IB docs/reduction/scripts/size_dedup_2752.py "$OUTPUT/stage_r4/src"`.
The in-memory pass verifies byte equality of Uniform2754FinalPostedLong
and Uniform2754FinalFixedRow, removes the former and redirects its one
import. It measures **1,512 B** removed including the shorter name and
checks for leftover mentions. These files contain local notation.
Their effects and downstream packed delta have not been kernel tested.
No changes to the production packer.

## RT-01 minification

Use the same R4 commands above at source
`e14a14b9617168f9055f850be9b8a6d0be7b5c2f`, then run
`python3 -IB docs/reduction/scripts/size_minification_2752.py "$PACKER" "$OUTPUT/stage_r4/src"`.
For the measurement I reused the RT-06 R4 copy with the single changed
reachable module SignLogPhysicalBoot2752 restored to its older version,
applying the same exclusions. The byte totals at R4, R3 and R1 agree
with the original RT-01 run. Each saving below is measured in UTF-8
bytes. R1 counts comment tokens minus their one-space replacements,
then identifier deltas classified by the case of the generated name,
then the layout residual.

| Pass | B removed |
|---|---:|
| R4 declaration and context pruning | 10,236,751 |
| R3 literal packing net of codec | 2,277,398 |
| R1 comments and docstrings | 2,379,087 |
| R1 layout and delimiter tightening | 2,585,931 |
| R1 declaration names | 2,227,697 |
| R1 namespaces | 874,397 |
| R2 merging, option hoisting and wrapper net | 2,546,954 |

Inside R4 the removed diagnostic blocks include 965,257 B of #print,
137 B of #check, 459 B of examples and 66 B of #eval.
The 1,395 files with a single retained declaration/effect already
lost 1,070,002 B of declaration text. A scoped local renamer is
absent. Estimated saving **227,237 B** if every otherwise unchanged
occurrence in a module of a candidate name after have, let, intro or
obtain shrinks to two bytes. The screen misses other binders and can
overcount unrelated occurrences. This is a proxy, with zero credit.
