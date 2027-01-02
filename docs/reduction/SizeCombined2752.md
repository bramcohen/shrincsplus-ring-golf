# Combined S2 measurement on the reduced certificate

## Approach

Measure the nine source changes listed under RL-47 plus RS-08,
then compare packers on the same input and apply RS-18 followed
by RS-17. The original S2 measured 54,093,672 B on this machine
as recorded in SizeNames2752. A sum of individual raw savings is
an unreliable estimate because shaking and literal encoding precede
the final source check.

## Constructing the source tree

Run `python3 -IB docs/reduction/scripts/size_combined_2752.py`
in a checkout with the manifest revisions and their parents available.
The temporary index starts from
`561069c34debdb36deebb6ee699de37850895de3`. Apply only src changes.
Require each original blob to match its recorded parent, including
absence for a new file. Reject a second edit to the same target.

There is one path translation. In the older tree the bin 5 rows
and proofs occupy a single file. Verify that the complete prefix
preceding the final namespace close in the newer parent is identical
to the corresponding prefix in the older file. Replace only this
prefix with the regenerated rows. The older proof suffix stays
byte-identical.

Measured by the script, the 174 distinct paths give Git tree
`d51bc9e062e5247b0eddd42c40a648f7b418961f`. An independent
application using git apply --cached --3way with the same prefix
translation produced the same tree. Only the temporary index and
Git object database are used. No checkout of the tree is needed.

## Reproduction

Use the S2 command in SizeShakeAudit2752, replacing the src-dir
argument by --git-ref and the tree above. Use separate output and
summary paths at packer revisions
`17953096b66545ace60eec520c5f2be8699db627` and
`59a9719bcfaa79f0fb8065fbc8f1f5cc2ca62c5d`.
For each run apply the adjacent-open and name passes described
in SizeNames2752. Check the three resulting trees separately with
the pinned venue checker. Full elaboration and the comparator
remain separate obligations.

## Measured results

All figures below are UTF-8 bytes. R4 through R1 are reported by
the packer. The adjacent-open row comes from pack_adjacent_opens.py.
The other venue rows use the pinned check_submission.py.

| Stage | v4 | v5 including RS-16 |
|---|---:|---:|
| R4 | 59,568,499 | 59,442,634 |
| R3 | 59,000,797 | 58,586,073 |
| R1 | 51,014,621 | 50,616,871 |
| R2 venue | 48,460,718 | 48,069,666 |
| After adjacent opens | 48,396,153 | 48,011,251 |
| After additional names | 47,982,646 | 47,630,721 |
| After escaping comment markers | 47,985,214 | 47,633,289 |
| Over 33,554,432 B | 14,430,782 | 14,078,857 |

Before escaping, both checkers reported ten unclosed block comments
in addition to size. The raw scanner interprets comment markers in
strings. The source changes at ad49831ea5, 3322c5540a and ef9054dce4
contain literal block openings. This input excludes RS-19.
Run the same size_combined_2752.py with `--escape OLD NEW` on the
venue directory after the name pass. This optional mode handles the
plain ASCII data strings found here. It encodes slashes next to hyphens
and hyphens followed by another hyphen as Lean hexadecimal escapes,
checking that reversing the substitutions recovers the entire string.
It is a staging experiment for these pins, not a general Lean lexer.
In both runs 503 strings in 31 files grew by 2,568 B in total.
The checker then reported only size, with 664 and 655 entries.

The final v5 result saves 6,460,383 B against the local original
54,093,672 B. No earlier isolated savings should be added again.
The measured matched v4 to v5 difference in final size is 351,925 B.
Within each run the 827-byte root statement matched byte for byte
across R2, the two passes together and the escaped result.
Its SHA-256 prefix is a27247c1cc04 on v4 and 22240396a947 on v5.
The different R1 name maps preclude comparing statement text across
versions. Solution.lean and claim.json matched within each run.
These are source measurements only. Neither package meets the size
limit. Full elaboration and comparator checks are open.

## RT-14b on the integrated bundle

Use the source commit directly. No patch from the temporary tree,
replacement literal, or separate reduction from the earlier table
is applied. Run in a checkout of packer v6 at
`9827e241a3f2d25f0b2534c849b8c5f6a145e379` containing the source
commit in its object database. Set OUTPUT to a fresh directory
and VENUE to the pinned venue checkout.

```sh
python3 -IB tools/pack2752.py --mode s2 \
  --git-ref 23bac364036feb0ddd7edc2f722462835f25f7e6 \
  --roots Uniform2752CertificateReduced --root-decls certificate_reduced \
  --venue-cert-decl Uniform2752Certificate2752.certificate_reduced \
  --emit-venue --post-shorten-names \
  --out-dir "$OUTPUT/venue" --summary-json "$OUTPUT/summary.json"
python3 -EB "$VENUE/verifier/check_submission.py" "$OUTPUT/venue"
```

The venue mode adds Images2752 and its three declarations to the
roots. v6 already runs the adjacent-open pass and the command
enables name shortening. Measure the emitted directory after
both passes, including Solution.lean and claim.json, since a
previous intermediate count need not have their final sizes.

To check overlap, compare the src blob IDs from git ls-tree -r
at 561069c34d, d51bc9e062 and 23bac36403. Of the 174 paths
changed between the first two trees, the bundle has 41 matching
the second tree, 128 matching neither tree, four still matching
the first tree and one absent (LateDirectCodec.lean). These are
measured path counts. A change of blob does not establish whether
a particular saving survives. In particular, do not deduct RS-08
again or add the standalone name and syntax savings.

### RT-14b measured results

| Stage | Bytes |
| --- | ---: |
| Input reachable from both roots | 63642480 |
| R4 | 52430094 |
| R3 | 52291726 |
| R1 | 45097338 |
| R2 including venue files | 42718399 |
| R5 including venue files | 42662669 |
| R6 as emitted | 42286924 |
| Separate diagnostic with escaped literals | 42287059 |

Through R6 these are packer measurements. The R5 diagnostic omits
867 bytes in venue files, so use the full input count to R6 for
that row. R6 recorded an unchanged 827-byte root statement with
SHA-256 f14f9f5ec8b637bf7f0f6f64bd5ee10c408181c0017672f8ccc9d9edea43b22d.

The pinned checker (check_submission.py SHA-256
421e7333407b8298d80257d354b3d0c5b26474ee303134e71e1fc2048842636f)
measured **42286924 bytes, 560 entries, 8732492 bytes above
33554432** on the emitted tree. It also reported unclosed block
comments in ReaderPack41E142 and ReaderPack41E169. Example string
prefixes in those files match Uniform2754ChainWarmProofTraceStream32Q18S1
and Uniform2754ChainWarmProofTraceStream64Q19S5 respectively
by literal search at the source pin.

For a like-for-like comparison with RT-14, apply the separate
`--escape` mode described above. Measured by that script, 36
literals in nine files grew by 135 bytes. Running the same checker
on that copy gave 42287059 bytes and 560 entries, with only the
size error. The gap is 8732627 bytes. This diagnostic is 5346230
bytes smaller than the corresponding 47633289-byte RT-14 result.
It is not a measurement of any later hotfix commit. These checks
do not establish Lean elaboration, kernel acceptance or comparator
success.

## RT-14b control with packer v8

Repeat the RT-14b command above with a clean packer checkout at
`99ac71164ce3a1eff964f6b0e448caccaaee939e` and a new OUTPUT.
Use the same source, checker, S2 mode, declarations and shortening
flag. The packer supplies its own Base85Codec2752. Between v6
and v8 both the codec and the rules for eligible literals change.
The R1 spacing pass also changes. The measured difference between
these runs includes the intervening v7 work.

R4 again measured 13762 modules. R3 added the codec and reported
2250 replacements. R1 renamed 42335 symbols. The R2 pack contained
559 pack files. Scope coalescing changed 542 files, with a total
reduction of 1278608 bytes. Adjacent open compaction reported
5726 merges. Include the 867 bytes of venue metadata and root file
when comparing the intermediate steps.

| Measured stage including venue overhead from R2 onward | Bytes |
| --- | ---: |
| R4 | 52430094 |
| R3 | 52318157 |
| R1 | 44299261 |
| R2 | 41615634 |
| R5c | 40337026 |
| Adjacent opens | 40308396 |
| R5b | 40176636 |
| R5b with separate escape diagnostic | 40176771 |
| Diagnostic R6 with compatible matcher | 39841743 |
| Diagnostic R6 plus escapes | 39841878 |

### Root matcher

The command with `--post-shorten-names` fails at the assertion
`len(statements) == 1` in PostShortenNamesR6.py. Earlier R5b
rewrites 65880 declarations, including the one at line 23 of
ReaderPack41E556.lean. It starts with `lemma certificate_reduced`.
R6 expects `theorem certificate_reduced`. The emitted directory
at the failure is complete through R5b. Omitting the flag stops
at that boundary.

In a temporary copy of generators/PostShortenNamesR6.py replace
the single regex prefix `^theorem certificate_reduced` with
`^(?:theorem|lemma) certificate_reduced`. Keep the remaining
pattern and all assertions. From the packer checkout, set MATCHER
to that copy and run

```sh
python3 -IB "$MATCHER" "$PWD" "$OUTPUT/venue" "$OUTPUT/post"
python3 -EB "$VENUE/verifier/check_submission.py" "$OUTPUT/post"
```

This diagnostic preserved the unique 807-byte statement through
shortening, with SHA-256
`38d7354c411f8f492fe043d3aa125ab0d5e2ebf7d541025fc7c75c001658aeb0`.
It also preserved Solution.lean byte for byte and checked the
334893-byte reduction against the renaming counts. This comparison
is within the v8 run, since the v6 statement has different spacing
and a different declaration keyword.

The pinned checker counted 560 entries at both boundaries and
reported the same two unclosed comments as v6. The R5b excess
was 6622204 bytes. The diagnostic R6 excess was 6287311 bytes.
Applying the escape procedure separately at each boundary added
135 bytes in 36 strings across nine files, leaving just the size
error. After both diagnostics the gap was 6287446 bytes. Relative
to the escaped v6 run this saved 2445181 bytes. These figures do
not show that the packed sources elaborate or pass the comparator.

## RT-14c on bundle e

The measured source is the tip returned by git ls-remote for
bramcohen/bundle-0101e at the time of the run. Keep the v8 checkout
`99ac71164ce3a1eff964f6b0e448caccaaee939e` and the checker above.
Use a new OUTPUT. No overlay, escape or matcher change is needed
for this measurement through R5b.

```sh
python3 -u -IB tools/pack2752.py --mode s2 \
  --git-ref 802e8935756ad70416af909034c2728daa70eaa7 \
  --roots Uniform2752CertificateReduced --root-decls certificate_reduced \
  --venue-cert-decl Uniform2752Certificate2752.certificate_reduced \
  --emit-venue --out-dir "$OUTPUT/venue" --summary-json "$OUTPUT/summary.json"
python3 -EB "$VENUE/verifier/check_submission.py" "$OUTPUT/venue"
```

| Measured stage | Bytes |
| --- | ---: |
| Two-root input | 62763901 |
| R4 | 53283668 |
| R3 | 53212614 |
| R1 | 44983288 |
| R2 including venue files | 42145104 |
| R5c including venue files | 40841539 |
| Adjacent opens including venue files | 40811259 |
| R5b including venue files | 40670265 |

The pinned checker measured **40670265 bytes and 553 entries**.
Only the 33554432-byte limit failed. The gap is 7115833 bytes.
The largest R2 file was ReaderPack41E104 at 1616334 bytes.
R5c changed 536 files, adjacent open compaction made 6056 merges
and R5b rewrote 70497 declarations.

Compared to the same v8 R5b boundary on RT-14b, this is an
increase of 493629 bytes despite 878579 fewer raw bytes.
SizeProviderOverlap2752.md gives the change in reachable receipts.
There was no extra subtraction for the older name pass or for
any separately measured source change.

For comparison only, run the separate MATCHER command above on
this output. ReaderPack41E549.lean line 23 now declares the
root as a lemma. The compatible matcher verified the unchanged
807-byte statement within the pass, SHA-256
`bb3282436b9975f75e31668e2d80d4c8c955a0fb59d619513b028a068c97f581`.
The pinned checker measured 40336683 bytes and 553 entries, with
only the size error. This leaves 6782251 bytes to remove. The
333582-byte improvement is conditional on the matcher change.
Neither run checked elaboration, kernel time or the comparator.

## Matched v9 control on RT-14c

Use the previous command with the same source and checker in a
clean checkout of packer
`c1dd2c8baa4ad05336a7c5bb18f679ff57dfc750`.
Set OUTPUT to a fresh directory and add `--post-shorten-names`.
No edits to the matcher, source or packer are needed. R5b now
keeps the root theorem keyword. P549.lean line 23 declares
certificate_reduced and the built-in R6 assertion reports
the same 801-byte statement before and after shortening, SHA-256
`c4290edeed72c5fa5181101ccd8e79e54e9351b394c64bf8bf0dd8df123ddab9`.

| Measured stage | Bytes |
| --- | ---: |
| R4 | 53283668 |
| R3 | 53212614 |
| R1 | 44718960 |
| R2 including venue files | 41842170 |
| R5c including venue files | 40273735 |
| Adjacent opens including venue files | 40246010 |
| R5b including venue files | 40105026 |
| R6 including venue files | 39779356 |

The pinned checker measured **39779356 bytes and 553 entries**,
with the size limit the only error. The gap is 6224924 bytes.
The v9 run through R5b measured 40105026 bytes. This is 565239
bytes below R5b on v8. The final shortening pass saved 325670
more, giving a total improvement of 890909 bytes over unmodified
v8 through R5b. Comparing both runs through R6 instead, with the
v8 matcher diagnostic, gives a difference of 557327 bytes. These
comparisons share the same v9 result. They cannot be added.
Neither package has been verified here by full elaboration and
comparison.

## RT-14c with v10

Repeat the RT-14c command above with a fresh OUTPUT for each
run, using the unmodified packer checkout
`cc253bda981003a207fd69483d4787321c634b51` and adding
`--post-shorten-names`. The first run keeps the previous
802e893575 source as a control. For the second, set `--git-ref`
to `6c4b9025e86ca74709ea88e0232226e6e2f048dc`, the tip of
bramcohen/bundle-0101e when the v10 request arrived. No separate
credit for earlier compactions is included.

| Measured stage | Control B | Updated B |
|---|---:|---:|
| R4 | 53,283,668 | 52,857,366 |
| R3 | 53,212,614 | 52,786,312 |
| R1 | 44,718,960 | 44,410,641 |
| R2 with venue files | 41,781,821 | 41,549,222 |
| R5c with venue files | 40,082,043 | 39,883,993 |
| Adjacent opens with venue files | 40,082,043 | 39,883,993 |
| R5b with venue files | 39,941,059 | 39,743,575 |
| R6 with venue files | 39,619,019 | 39,434,927 |

The pinned checker measured 553 and 549 entries respectively.
The only error in either run was the 33,554,432-byte limit,
exceeded by 6,064,587 and 5,880,495 bytes. The packer change
alone saved 160,337 bytes against v9. The new source saved a
further 184,092 bytes with the same packer.

R6 checked exact equality of the 801-byte root statement before
and after shortening in each run. The control digest is unchanged
from v9. The updated digest is
`016a690fb8424c28c28f0d2e90062232402ff1f4187efaae427005c533a78008`.
Comparing the theorem headers in P549 and P545 up to the
certificate conclusion shows nine distinct identifier substitutions
between the two runs. The statement still has hypotheses. Neither
run establishes elaboration or comparator acceptance.

These v10 results are for sizing only. As reported on #603,
moving a scoped option past a bare open can change the scope
of that open. The lead cleared the pinned input for this size
measurement. The general v10 rewrite still needs replacement
before landing. R6 statement equality does not check option
handling in earlier stages.

### SharedRows update

The branch advanced during the v10 measurement. Repeating the
same command, including R6, with source
`d45d5499ce94c6499e5dd9ea2fbdf94b1adfb3b0` measured 52,656,555
bytes after R4, 52,585,501 after R3 and 44,247,366 after R1.
With venue files included, R2 measured 41,393,599 bytes and
R5b measured 39,589,114. R6 preserved its 801-byte statement
and saved 307,647 bytes. The pinned checker measured 39,281,467
bytes and 549 entries, still 5,727,035 bytes over the limit.
Size was the only checker error. This saves 153,460 bytes
against the 6c4b9025e8 run, including changes to SharedRows,
PairedLowProfile and RetainedRankPacking. The same scope and
verification qualifications apply.

### Matched v11 control and updated source

Run the same RT-14c command with R6 on the unmodified packer
`d15ad81a7a489fc228010b4df17b6402d8bdc5db`. Use d45d5499ce
from the preceding comparison as the control. For the second
run set `--git-ref` to
`084990a9ed812b6746b4a7ac81d6e46c04488efd`. The measured
stage sizes include venue files from R2 onwards.

| Stage | Control B | Updated B |
|---|---:|---:|
| R4 | 52,656,555 | 52,555,624 |
| R3 | 52,585,501 | 52,484,570 |
| R1 | 44,246,977 | 44,165,673 |
| R2 | 41,418,273 | 41,336,970 |
| R5c | 39,433,919 | 39,342,405 |
| Adjacent opens | 39,433,919 | 39,342,405 |
| R5b | 39,294,357 | 39,203,879 |
| R6 | 38,993,800 | 38,903,687 |

The control improves on v10 by 287,667 bytes. Updating the
source under v11 saves a further 90,113. R6 preserved the
801-byte statement in both runs. The control digest matches
the previous run on that source. On the new source it is
`44d977a9633cf2e825ea369de2eede4ff71f703ae74858a001ecf1845add1835`.

The pinned checker measured 549 entries for each and reported
only the size error. The control exceeded the limit by 5,439,368
bytes and the update by 5,349,255 bytes. These figures exclude
certificate assembly and do not establish a clean packed build,
comparator acceptance or discharge of the named hypotheses.

**Build blocker in both v11 controls.** As a follow-up to
[g6m42's assembly finding](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8298468298),
compare src/Alias29DpMath.lean line 126 with emitted
ShrincsGolfCandidate/P48.lean line 1341. The original
`(BitVec.ofNat_add ..).symm` becomes `(BitVec.wB ..).symm`
on d45d5499ce and `(BitVec.qZ ..).symm` on 084990a9ed.
The local lemma name changed along with the external reference.
The venue checker's size results therefore describe broken
packages. The root equality test does not check this reference.
The estimate needs remeasurement after repairing the renamer.

### RP-1 on the joint #623 and bundle tree

Run `python3 -IB docs/reduction/scripts/size_rp1_closing_2752.py`.
The script merges bramcohen/bundle-0101e at b3f589989c with the
indicated #623 or RP-1 pin using git merge-tree. It walks both
Uniform2752CertificateReduced and Images2752 with the build
tool's header_imports. It excludes the external ShrincsGolf
library, including its measured 30 B top-level import stub,
and counts raw blob bytes once per local module.
The final flags record reachability of OutsideTripleOwnerKeepTotal,
ChainWarmFour, JointShiftDeck and JointMonotone, in that order.

| Cumulative pin | Modules | Source B | Removed B | Added B | Change on common paths B | Net change B |
|---|---:|---:|---:|---:|---:|---:|
| f490388a89, control | 15,169 | 62,757,417 | | | | |
| 1775d3c2a0, Rim invoice | 15,044 | 62,246,839 | 511,204 | 0 | +626 | −510,578 |
| 13fc94fdb7, older Warm | 15,043 | 62,240,601 | 6,290 | 0 | +52 | −6,238 |
| 105c9621bd, supplied deck | 15,043 | 62,241,278 | 0 | 0 | +677 | +677 |
| 78a223ddf7, generic owner | 15,041 | 62,234,935 | 10,738 | 4,101 | +294 | −6,343 |
| 57c116f118, forward price | 15,043 | 62,236,408 | 4,955 | 7,959 | −1,531 | +1,473 |
| d10bd99adc, lane identities | 15,043 | 62,231,112 | 5,657 | 4,652 | −4,291 | −5,296 |
| 0d45856518, owner sum | 14,879 | 61,576,252 | 663,923 | 8,965 | +98 | −654,860 |
| 9016e1756c, installed proof | 14,879 | 61,576,260 | 0 | 0 | +8 | +8 |
| 6b701cfe52, Warm values | 14,881 | 61,577,589 | 0 | 2,118 | −789 | +1,329 |
| 9e222c91ca, low consumers | 14,883 | 61,578,492 | 0 | 5,867 | −4,964 | +903 |
| d495f8e947, late charge | 14,885 | 61,579,318 | 0 | 1,085 | −259 | +826 |

These are measured source bytes against the previous row. The
total decrease is 1,178,099 B. The invoice step removes 125 modules.
The second step removes just ChainWarmFour from this closure.
The third changes the statements and their use while preserving
the dependency set. The fourth removes three modules and adds
one. The fifth removes one module and adds three.
The lane change swaps one module for one. The owner sum change
removes 166 modules and adds two.
JointShiftDeck remains reachable throughout, including
through JointShiftJoined. The supplied-deck consumer still
needs a proof of Due and the charge for the same deck. The
size screen neither checks elaboration nor prices that missing
supplier. A source byte does not imply a packed byte saved.

At 57c116f118 there are two imports of JointShiftDeck, one in
LocalFourNatural and one in JointShiftJoined. Detaching either
individually loses zero modules. Detaching both exposes 1,860
raw bytes in just the deck proof. JointShiftForwardPrice still
imports JointShiftDeckValue. Removing both the proof and value
exposes 3,440 raw bytes. The row computation remains reachable
through JointShiftFused and the roll through JointShiftAdd and
JointShiftZero. Removing both plus JointShiftForwardPrice exposes
25,665 raw bytes. These are measured import cuts with no charge
for the absent proofs and no overlap credit. Both JointShiftJoined
and JointShiftWild consume the forward price.

At 9e222c91ca the two parents of JointShiftDeck are unchanged.
The row and roll proofs now have only JointShiftDeck as a direct
importer. Measured by omitting both LocalFourNatural and
JointShiftJoined, six modules totaling 13,342 B drop out,
including those proofs. JointShiftWild still needs the forward
price, which imports the deck value. Omitting RetainAssembly
alone drops six modules totaling 16,648 B but keeps all five
watched Shift modules. These are separate source experiments,
with no charge for replacement proofs and no additive credit.

At both 9e222c91ca and d495f8e947, omitting LateDirectLow345
and LateDirectLow6 removes three modules totaling 14,829 B.
LatePort is their sole direct importer. Omitting LatePort alone
removes 961 modules totaling 6,313,444 B including those three.
These are measured source cuts with no replacement charge.
At the later pin LateCap remains reachable via LocalFourHM1Caps
even when LatePort is absent. Splitting off the arithmetic
comparison does not discharge any part of the charge bound.

#### Matched package measurements

Use a diagnostic copy of packer 8d62cda3ff2124a9b26f7bf76a2dd6fb7d263c97.
These runs use the same two external-name guards as the #623 control.
In Lean 4.33.1 with Mathlib and ShrincsGolf imported, collect the
distinct string components of noninternal constant names. The
measurement used the following query outside the submission.

```lean
import Mathlib
import ShrincsGolf
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let mut names : Std.HashSet String := {}
  for (n, _) in env.constants do
    if !n.isInternal then
      for c in n.components do
        if let .str _ s := c then
          names := names.insert s
  IO.FS.writeFile "segments.txt" (String.intercalate "\n" names.toList ++ "\n")
```

Measured 258,322 distinct strings. Sorted by Unicode code point
with LF after every string, the file has SHA-256
17c22b622b19f6c75037e4f51a8c2663b7d607db0e6cee9dadfb8b567bcdfba8.
Use this set for both source and destination protection. In
MinSyntaxR1.collect_rename_map, extend forbidden and initialize
used_idents with the set before walking modules. In
PostShortenNamesR6, extend frozen before computing used.
These guards and the literal cutoff are part of the experiment.
There is no soundness claim for the rest of the transformations.

For each merge tree above, use its exact src directory and an
empty output location. The equivalent Git invocation below takes
the printed tree object as TREE. Run from the diagnostic packer
checkout with the merged objects available. Use the same pinned
venue checker as for the earlier controls.

```sh
python3 -IB tools/pack2752.py --mode s2 --git-ref "$TREE" \
  --roots Uniform2752CertificateReduced --root-decls certificate_reduced \
  --venue-cert-decl Uniform2752Certificate2752.certificate_reduced \
  --min-hex-digits 17 --emit-venue --post-shorten-names --out-dir "$OUTPUT"
python3 -EB "$VENUE/verifier/check_submission.py" "$OUTPUT"
```

The merged control imports ShrinkTrimComplete2752 but finalPrice
still projects Fusion.completed34. The installed proof is
Fusion.completed34_by_rows. Treat the control and all stages
through 0d45856518 as incomplete. In particular, the shaker
can omit the supplier. The 9016e1756c change repairs that reference.
For a matched control, apply only the same change to the merged
f490388a89 control. The resulting tree is
715f0b2b30e97dc42e880c7bfdf0726c3c4ca8a6.
The change adds eight source bytes and restores 67 files and
353,552 B at R4 on that control, all measured.

To reproduce the paired measurement before 9016e1756c, start
with the merge tree printed for the stage and set TREE to its
object ID. Use a disposable index in a fresh directory.

```sh
(
  set -eu
  scratch=$(mktemp -d)
  export GIT_INDEX_FILE="$scratch/index"
  path=src/Uniform2754ChainRimAccepted.lean
  fix=9016e1756c17d8729bb82883a879a02b7c47cee1
  test "$(git rev-parse "$TREE:$path")" = "$(git rev-parse "$fix^:$path")"
  git read-tree "$TREE"
  git update-index --cacheinfo "100644,$(git rev-parse "$fix:$path"),$path"
  git write-tree
  rm "$GIT_INDEX_FILE"
  rmdir "$scratch"
)
```

Use the resulting ID as TREE for the packer. Measured on
0d45856518 this gives exactly 7d358bd8cf17914299fff2ac5249f60e96c683b1,
the merged 9016e1756c tree. This checks the pairing independently
of the sizes.

The guarded control measured 39,602,894 B in 577 entries before
repair and 39,862,790 B in 586 after repair. The measured increase
is 259,896 B. The latter control is 6,308,358 B over the cap.
The checker reported only the size excess on both. Neither run
establishes that the packed proofs elaborate.

The following measurements use the same installed Rim proof
on both sides. The owner sum row includes the preceding changes.
The checker counted entries in the emitted directory.

| Source with corrected proof | R4 B | R1 B | Packed B | Entries | Over 32 MiB, B |
|---|---:|---:|---:|---:|---:|
| f490388a89 control | 53,375,232 | 44,985,604 | 39,862,790 | 586 | 6,308,358 |
| 1775d3c2a0 invoice | 52,938,174 | 44,596,566 | 39,509,929 | 583 | 5,955,497 |
| 13fc94fdb7 older Warm | 52,938,102 | 44,596,494 | 39,509,929 | 583 | 5,955,497 |
| 105c9621bd supplied deck | 52,933,429 | 44,592,983 | 39,505,974 | 582 | 5,951,542 |
| 78a223ddf7 generic owner | 52,928,245 | 44,588,670 | 39,503,982 | 582 | 5,949,550 |
| 57c116f118 forward price | 52,929,597 | 44,589,830 | 39,503,740 | 582 | 5,949,308 |
| d10bd99adc lane identities | 52,928,058 | 44,588,291 | 39,503,773 | 582 | 5,949,341 |
| 0d45856518 owner sum, exactly 9016e1756c | 52,536,351 | 44,260,755 | 39,216,859 | 581 | 5,662,427 |
| 6b701cfe52 Warm values | 52,537,661 | 44,261,969 | 39,216,876 | 581 | 5,662,444 |
| 9e222c91ca low consumers | 52,536,412 | 44,261,540 | 39,215,816 | 581 | 5,661,384 |
| d495f8e947 late charge | 52,536,063 | 44,262,002 | 39,215,946 | 581 | 5,661,514 |

The two packages at 1775d3c2a0 and 13fc94fdb7 with the installed
proof are byte-identical by `diff -qr`. The older Warm import
saves no packed bytes. The Warm values split costs 17 B and
the low consumer split saves 1,060 B, for a combined saving
of 1,043 B beyond the owner sum. The subsequent late charge
split adds 130 B on these roots, leaving a measured 646,844 B
saving compared with the corrected control.

Through the owner sum, savings are 838,881 B after declaration shaking,
724,849 B at R1 and 645,931 B in the package. The latter
already includes the invoice and owner changes. Do not add it
to their projected savings. The checker reported only the
size excess. The generic deck supplier and packed elaboration
remain gaps.

Without the correction, the owner sum measured 38,956,866 B
in 572 entries. That comparison would give 646,028 B saved.
The correction costs 259,993 B on the owner sum tree, or
97 B more than on the control. A fixed surcharge transferred
from the control would understate this package by 97 B.

#### Including the empty-row Reader roots

For the empty WITH_LENGTH experiment, use the same packer and
guards. Replace the roots and root declarations in the command
above with the following arguments. These are the ALT dictionary
in size_signer_joint_2752.py plus the certificate. Venue mode
adds Images2752 and its three declarations. The experiment retains
the signer. It includes no proof of the empty mask bound and no
credit for future Reader wiring.

```sh
--roots Uniform2752CertificateReduced Uniform2752ReaderRecord \
  SignLogCompleteAssembly2752 Uniform2752ReaderLog SignLogInstalledGridMean2752 \
  Uniform2752ReaderTags Uniform2752ReaderAtoms ReaderMeasureRep2752 \
  Uniform2752ReaderPanels Uniform2752ReaderCoverage Uniform2752ReaderIncidence \
  Uniform2752ReaderEmpty Uniform2752CoupledService Uniform2752ReaderDrawSplitLog \
  Uniform2752ReaderShortListsLog \
--root-decls certificate_reduced fixedFactors scope_retained_transfer scope_log \
  log_book_sub installed_eq lost_nn lost_small bill_mean prepared_direct \
  panels_service covers guard quote_history len_eq spTop spSuffix spBranch \
  spOwner inactive
```

| Merged source | R4 B | R1 B | Packed B | Entries | Over 32 MiB, B |
|---|---:|---:|---:|---:|---:|
| f490388a89 before repair | 53,145,418 | 44,819,933 | 39,689,735 | 581 | 6,135,303 |
| f490388a89 repaired | 53,498,970 | 45,099,686 | 39,949,531 | 590 | 6,395,099 |
| 9e222c91ca low consumers | 52,660,150 | 44,375,550 | 39,302,484 | 585 | 5,748,052 |

All three measured packages failed only the size check. Restoring the
proof with the Reader roots costs 259,796 B, so transferring the
259,896 B increase from the smaller control overstates the cost
by 100 B. The measured Reader increment on the repaired control
is 86,741 B. Adding the [estimated 839,734 B provision](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8296159457)
gives an estimated 40,789,265 B before further cuts, 7,234,833 B
over the cap. The provision is conditional and may overlap later
adapter measurements.

On 9e222c91ca the same Reader increment is 86,668 B. Measured
against the repaired control with these roots, RP-1 saves
647,047 B. This is 73 B more than the two-root saving. The
two measurements cover the same changes. With the same provision
the estimated total at this pin is 40,142,218 B before further
cuts. No single-panel adapter has been added to either tree.

#### Updating both integration pins

To separate recent bundle changes from the RP-1 effect, repeat
the empty WITH_LENGTH pair with the same packer, roots and guards.
Merge c68442e8883acfc59ad7fcb84a725bef353e7abf and
67b2aa14f06284452d3ff3cbed9b126e04490182 with
`git merge-tree --write-tree`. The measured result is
bd5f91e2b0c5046ed45d3d3c87da43afba9f50a9. Applying the
single proof correction as above gives the control
fc45b0d90f88aff44321809ad2af8e2931f97794.

For the other side, start from the uncorrected merge. Apply
the RP-1 source changes, which include the proof correction.
The following commands use a temporary index.

```sh
(
  set -eu
  scratch=$(mktemp -d)
  export GIT_INDEX_FILE="$scratch/index"
  git read-tree bd5f91e2b0c5046ed45d3d3c87da43afba9f50a9
  git diff --binary f490388a8905af3ce8f8badea8637b0502dc5871 \
    9e222c91ca42e6ec69a8d804cfa31f3c4dae6bbd -- src >"$scratch/changes"
  git apply --cached --whitespace=nowarn "$scratch/changes"
  git write-tree
  rm "$GIT_INDEX_FILE" "$scratch/changes"
  rmdir "$scratch"
)
```

The measured tree is 46fec9056e0834579d92b8142b489c411188596e.
Compared with `cmp`, the output of `git diff --binary` on src
between each pair of control and treatment trees is identical
across the two baselines. Each pair changes 55 source files.

This control reached 52,915,618 B at R4 and 44,575,230 B at R1
before ReaderPack41.profile failed at `end Single` in
Uniform2754ChainRepairSingle. Both are measured intermediate
totals. There is no packed size for that run. In c78f8f14f the
section boundary at line 10 interrupts the multiline variable
command and line 61 starts with a binder after an end command.
The earlier version has a single variable command spanning
both lines. A similar problem in Uniform2754ChainRepairLaneAdd
interrupts a multiline open command. Of the 27 changed hosts,
13 have an indented continuation after a section boundary.
This count is measured from the source, not an elaboration test.

#### Diagnostic control after the bundle reverts

Use the same empty WITH_LENGTH command. The bundle at
1aac672a7dab871296b68ac87e17e75f8b93ef83 conflicts with
67b2aa14f06284452d3ff3cbed9b126e04490182 on just
Uniform2754IncompleteD1RankPriceData2. Use the certificate
branch's copy to keep its generated family together. The
D1 files then match that branch byte for byte. Reverse only
the source changes from the RS-83 fold and retain the same
Rim correction. This is a diagnostic tree, with no build
or generator validation implied.

```sh
(
  set -eu
  scratch=$(mktemp -d)
  export GIT_INDEX_FILE="$scratch/index"
  cert=67b2aa14f06284452d3ff3cbed9b126e04490182
  bundle=1aac672a7dab871296b68ac87e17e75f8b93ef83
  fold=c78f8f14fb185c70784e235bc5a136d583a4848b
  git merge-tree --write-tree "$bundle" "$cert" >"$scratch/result" || test "$?" = 1
  git read-tree "$(head -1 "$scratch/result")"
  d=src/Uniform2754IncompleteD1RankPriceData2.lean
  git update-index --cacheinfo "100644,$(git rev-parse "$cert:$d"),$d"
  git diff --binary "$fold" "$fold^" -- src >"$scratch/reverse"
  git apply --cached --whitespace=nowarn "$scratch/reverse"
  r=src/Uniform2754ChainRimAccepted.lean
  git update-index --cacheinfo "100644,$(git rev-parse "9016e1756c:$r"),$r"
  git write-tree
  git diff --binary 715f0b2b30e97dc42e880c7bfdf0726c3c4ca8a6 \
    ad181c27d3b435ba3c8e85222e50e2f5650b1e16 -- src >"$scratch/treatment"
  git apply --cached --whitespace=nowarn "$scratch/treatment"
  git write-tree
  rm "$GIT_INDEX_FILE" "$scratch/result" "$scratch/reverse" "$scratch/treatment"
  rmdir "$scratch"
)
```

The first output, 1d01df67c197c159c0535d205c40a4d0b5690ee5,
is the control. The second, 1a85147e7290e24831826b183890c0e15991d675,
includes RP-1 through 9e222c91ca. Both measured packages failed
only the size check.

| Source | R4 B | R1 B | Packed B | Entries | Over 32 MiB, B |
|---|---:|---:|---:|---:|---:|
| Newer control | 52,981,515 | 44,635,196 | 39,702,654 | 585 | 6,148,222 |
| Newer control plus RP-1 | 52,163,153 | 43,925,956 | 39,071,956 | 579 | 5,517,524 |

The control shrinks by 246,877 B from the preceding repaired
Reader control. The same RP-1 changes now save 630,698 B,
which is 16,349 B less than the earlier saving. Using the
two measurements together, the later package with RP-1 is
230,528 B smaller than the earlier package with RP-1.

#### Independent build of the bank proof

The above measurements do not change the scale bank theorem.
On the standalone b8c762111 bundle with the price reference
and the existing FieldSimp import restored, the build stopped
in Uniform2754RimArithmeticScaleBanksClosed2752. Lean reported
a deterministic whnf timeout for unique_bank at the default
200,000 heartbeats. The stored equality in Bank identifies its
function with rows. Eliminating the equality before applying
reflexivity preserves the statement and avoids the timeout.

The [bundle fix](https://github.com/bramcohen/shrincsplus-ring-golf/commit/2d6e5be4b39e4cd247e2d87de75efb9eec6133f6)
on 1aac672a7 was checked separately with pinned Lean 4.33.1.
The following builds passed, with measured closure sizes of
9 and 38 modules respectively. The printed dependencies of
unique_bank and jobs_initial contain only propext.

```sh
python3 -IB tools/build.py Uniform2754RimArithmeticScaleBanksClosed2752
python3 -IB tools/build.py Uniform2754RimArithmeticScaleJobsClosed2752
```

#### Cost of retaining the repaired fold

Starting at 1a85147e7290e24831826b183890c0e15991d675, reapply
the src diff from c78f8f14f. In the following host files the
common prefix is Uniform2754ChainRepair.

* Evidence, GapBoundedCell, GapPackage, GapPartialFactor,
  GapRanked, GapWholeTable, Ledger, PostBill, Single and Tariff
  have isolated binder continuations. After a standalone
  section or end, if the next nonblank line is an indented
  binder starting with an opening brace, replace the indentation
  with the word variable followed by one space.
* LaneAdd, Moment and Quoted have incomplete open commands.
  Complete the common Transition list ending in many bucket
  with a space and `uncovered started charge bucketHit StatePrice)`.
  Delete every isolated indented line containing that suffix,
  including its line break.

The measured diagnostic tree is 163fc9c2e4feb4eea0b506441ab0d3f4e05bba4d.
Using Lean.Parser.testParseFile in a Lean 4.33.1 environment
with Mathlib imported, all 13 originals failed and all 13
repairs parsed. A second pass on all 71 files changed by the fold
parsed the 27 hosts and 44 import stubs. This checks syntax only. The measured import
closure of the repaired hosts on 1aac672a7 contains 2,277 modules
with no missing imports or excluded tables according to
tools/build.py --check-imports. Full kernel checking remains open.

Measured with the same Reader roots, R4 is 52,136,513 B, R1
is 43,900,706 B and the package is 39,069,607 B in 578 entries.
The checker reports only the size excess. Relative to the
reversal this saves 26,640 B at R4, 25,250 B at R1 and just
2,349 B in the package. This is below the project's 10 KB
packed threshold.

#### Certificate branch after the D1 conflict resolution

Merge c405ed2e7afccde9384fca29cbc6f64ece9d6d5d with
9e222c91ca42e6ec69a8d804cfa31f3c4dae6bbd using git merge-tree.
The measured result is 61a7f95ae6626330bc4d969d89ef7dc7e4c6c184.
Apply the same 13 host edits. The resulting tree
5fbf179c82cfaae53630a209680f16c9f283c94e differs from
163fc9c2e4feb4eea0b506441ab0d3f4e05bba4d only in the six
D1 rank cache and price data files. Reverse the same 55-file
RP-1 source diff to obtain the matched control
a0439cec33f45e80a352ab302382cd2d4d221702. This keeps the
Rim proof correction. The [separate parser failures](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8300351624)
reported on the certificate branch are still open on these trees.

| Source | R4 B | R1 B | Packed B | Entries | Over 32 MiB, B |
|---|---:|---:|---:|---:|---:|
| c405ed2e7 with corrected references and hosts | 52,996,982 | 44,643,713 | 39,734,440 | 584 | 6,180,008 |
| Through 9e222c91ca | 52,178,620 | 43,934,367 | 39,103,268 | 578 | 5,548,836 |

Measured with the same guarded packer, the saving is 631,172 B.
The six D1 changes add 33,661 B to the RP-1 package compared
with the earlier corrected fold. Both packages fail only size
in the static checker. The source parser failures are not
covered by that check.

#### Matched front comparison with Heavy retained

Run `python3 -IB docs/reduction/scripts/size_rp1_front_2752.py`
in a full checkout. The replay writes Git objects and uses a
temporary index. It merges the certificate at c405ed2e7 with
d495f8e947, then applies the same 13 host repairs. The comparison
applies precisely the src diff of Cedar's 7b3f0fd670 against
1aac672a7. The script checks the binary diff and verifies that
the reachable files with Heavy in their names have identical
paths and Git object IDs. Both sides import HeavyInputs2752
from the certificate and use LargePort.heavyInputs_closed.

Measured by header_imports on the two resulting source trees,
using the same extra Reader roots as above for the full graph:

| Roots | Before modules | Before B | After modules | After B | Change B |
|---|---:|---:|---:|---:|---:|
| InteriorPairFastEval2752 | 5,902 | 17,908,224 | 5,224 | 15,518,883 | −2,389,341 |
| Full certificate and Reader | 14,470 | 61,108,322 | 14,472 | 61,121,695 | +13,373 |

The evaluator loses 680 modules and adds two. Every old module
remains reachable from the full roots. Two additions contribute
14,935 B and the common paths shrink by 1,562 B. All 120 Heavy
paths totaling 312,777 B remain. The smaller evaluator closure
alone gives no credit against the package cap.

The replay also emits a separate header projection from the
control, before applying Cedar's front changes. It selects the
246 files with newly added inferred-type theorem headers in the
67b2aa14f to c405ed2e7 diff, changes the 844 affected headers
to abbrev and changes the two length defaults to use by rfl.
This follows the candidate discussed on #629. There is no
claim that these substitutions will elaborate.

Measured with the same extra Reader roots as before, the control
at d495f8e947 has R4 52,178,271 B, R1 43,934,829 B and a final
39,103,691 B in 578 entries, up 423 B from 9e222c91ca. The
projection has R4 52,177,469 B, R1 43,934,027 B and a final
39,104,505 B in 578 entries. Both fail only the size check.
The 802 B saving at R1 persists through R5c. The subsequent
lemma pass makes 66,401 rewrites in the projection instead of
67,209, giving up 1,616 B. Post-shortening saves the same
260,239 B on both sides, leaving the projection 814 B larger.

For the separate front measurement use 53a7cd7a32a1047f0fc343c4a6b2b9a6a9df8565
and 3a57f83040b818001c550f02bf566b85ab405c3d from the replay.
With the same Reader roots and Heavy installed, the measured
front package reaches 52,190,308 B at R4 and 43,942,129 B at R1,
then 39,110,005 B in 578 entries. Its only checker error is size.
This adds 12,037 B at R4, 7,300 B at R1 and 6,314 B packed
relative to the control. The 58-file front diff and the
248-file header experiment are separate comparisons.

#### Conditional Heavy dependency comparison

The same script also omits HeavyInputs2752 from the header
graph, either alone or after removing the L, B, K and C roots
listed in size_provider_overlap_2752. It reports the marginal
loss of reachable modules and source bytes from omitting H in
each case. The three live flags after each omission indicate
S1bCheckFast, S1bEvalGen2752 and RetainedFrontSieveFast.

| Other omissions | Before front, modules | Before front, B | After front, modules | After front, B |
|---|---:|---:|---:|---:|
| None | 438 | 1,657,562 | 1,081 | 3,957,752 |
| L, B, K, C | 1,011 | 4,018,977 | 1,654 | 6,319,167 |

Measured by header_imports, in both comparisons the extra 643
modules total 2,300,190 B on the newer tree. All 643 are among
the evaluator's lost imports. With H omitted the full source
shrinks by 2,286,817 B after including the front changes.
S1bCheckFast remains reachable before the split and drops out
after it. Restoring an import of the old checker can restore its
dependencies. This screen assumes no such imported replacements
and prices neither their proofs nor the resulting packed graph.

#### Cost of preserving parser tokens and record layout

Keep the inferred-header projection described above, tree
`fe2a48ca852176ba01eb641c0af254fd643b150e`, the extra Reader
roots and the guarded v13 packer. Apply the shaker and minifier
changes from #689 to the corresponding functions in that packer,
retaining the v13 delimiter rules and frozen-name guards. The
first patch uses `b08807f9f4ed191a4fe31435730950ae7800bb25`.
The intermediate run changes only the indentation branch on top
of that patch. The final run includes the narrower token tests
in `9d34de203b53fb9294aeb7995e7308911c80039b`.

All figures below are measured bytes from the stage summaries
and the pinned submission checker. Each submission has 578
entries and fails the size check alone.

| Changes | R4 | R1 | R2 | Final |
|---|---:|---:|---:|---:|
| Control | 52,177,469 | 43,934,027 | 41,294,867 | 39,104,505 |
| Local opens and broad token tests | 52,176,669 | 43,945,118 | 41,305,386 | 39,115,091 |
| Also preserve record layout | 52,176,669 | 43,948,926 | 41,309,194 | 39,118,899 |
| Narrow token tests | 52,176,669 | 43,941,227 | 41,301,495 | 39,111,721 |

The final change costs 7,216 B against the control. It leaves
5,557,289 B over the cap. Counting lines in the packed candidate
sources gives 98 bare `open in` and three `namespace GL` lines
before, zero of either after. The literal pattern `≤[ims]` occurs
3,390 times before and twice after. Both remaining matches also
occur in the source projection, in Uniform2754HighSourceTop at
line 53 and Alias29ContactsPairTape at line 45. These counts
measure text changes. Full elaboration remains a gap.

#### RS-37 and the Heavy and Late replacements

The RS-37 lines in `size_rp1_front_2752` measure reachability
by walking imports from the certificate, Images and the extra
Reader roots. Both replay trees give the same results. The
three indicator columns below record whether each module is
reachable. The last column sums raw source bytes for those
modules alone.

| Omitted provider | SweepDonor | SweepBoardPrice | LateProductFastDPRates | Raw B |
|---|---:|---:|---:|---:|
| None | 1 | 1 | 1 | 295,206 |
| Heavy | 0 | 0 | 1 | 104,189 |
| Late | 1 | 1 | 0 | 191,017 |
| Both | 0 | 0 | 0 | 0 |

In the control for the parser comparison, the measured R1 file
sizes including imports are 86,920 B, 68,819 B and 88,703 B in
table order. Compaction of these files contributes zero additional
bytes to a plan that removes both providers without reintroducing
any of these dependencies. Recheck the imports of the actual
replacements before using this conclusion. Neither replacement
is proved by the reachability test.

#### RS-38 and RS-59 after the stopped signer and provider cuts

The RS-38/59 rows use the same two trees as RS-37. For the
stopped signer, start at CONTROL, ALT, KEEP and PRICE from
`size_signer_joint_2752`. Block OWNER and WALK and omit the
single WITNESS to FIRST import. Then block the listed providers.
K stands for RankSlicesAll and C for ScalarAllV2.

Measured reachable module counts and raw bytes by import
traversal agree on both trees. The last column covers the
FinalPProduct modules ScalarV2, EventsV2, QuietPinV2 and C1cProto.

| Scenario | SignLogCapNondraw2752 | SignHT prefix | FinalPProduct group |
|---|---:|---:|---:|
| Full | 1 / 83,384 | 20 / 161,113 | 4 / 262,451 |
| Stopped | 0 / 0 | 20 / 161,113 | 4 / 262,451 |
| Stopped without K | 0 / 0 | 20 / 161,113 | 2 / 130,040 |
| Stopped without C | 0 / 0 | 20 / 161,113 | 3 / 205,409 |
| Stopped without K and C | 0 / 0 | 20 / 161,113 | 0 / 0 |
| Stopped without H, L, B, K and C | 0 / 0 | 20 / 161,113 | 0 / 0 |

Only SignHT survives the combined screen. In the measured R1
control used for the parser comparison, the 20 SignHT files
total 134,031 B. Strip surrounding whitespace from each line.
Ignore lines beginning with a word from the following list
followed by a space — import, open, set_option, namespace,
end, section, variable. Pool the remaining lines across files
and sum the UTF-8 lengths of all copies after the first for
each distinct line. This measures 9,512 B of repeated text,
including 7,963 B on lines of at least 20 B. This screen
does not measure the cost of naming or invoking shared proofs.
It gives no packed-size credit for line sharing. The stopped
signer and replacement providers still need proofs.

#### Which RS-66, RS-67 and RS-73 files survive?

The RS-66/67/73 rows extend the previous traversal. Each cell
reports measured reachable modules and raw source bytes.
The joint columns apply the stopped signer and all five
provider omissions. Front refers to the actual source patch
from the replay, conditional on the rest of that plan.

| Prefix | Full before front | Joint before front | Joint after front |
|---|---:|---:|---:|
| Uniform2752S1b excluding Load | 9 / 174,745 | 7 / 138,865 | 0 / 0 |
| Uniform2752Total | 7 / 61,075 | 7 / 61,075 | 7 / 61,075 |
| Uniform2753 | 26 / 168,495 | 5 / 29,282 | 5 / 29,282 |
| Wire | 7 / 60,649 | 6 / 57,318 | 6 / 57,318 |
| Uniform2752FinalPProductRankBridge | 10 / 319,817 | 0 / 0 | 0 / 0 |
| Uniform2752FinalPProductStepsR | 11 / 317,526 | 0 / 0 | 0 / 0 |

For RS-73, omitting K alone after the signer change already
drops both groups. Omitting C alone leaves both intact.
After the combined cuts and front, RS-66 retains 61,075 raw B
and RS-67 retains 86,600 raw B. Each is below the 150 KB
raw-family threshold. The replay prints the surviving names.

Cross-referencing these names with the R1 control before the
cuts gives measured file totals of 3,188 B for Total, 19,491 B
for Uniform2753 and 32,766 B for Wire. Total1DMath and
Total1DTight have no emitted files in that control. These
intersections are diagnostics. They give no additional packed
savings without a matched repack of the actual replacements.

#### RT-05 after materializing the symbolic runs

The old timing sweep and the live certificate no longer have
the same targets. Run `docs/reduction/scripts/size_block_callers_2752.py` to reproduce
the following measured source counts. It counts lines starting
with optional whitespace, the command name `shrincs_block`
and whitespace. Local import traversal uses `header_imports`
and excludes the external ShrincsGolf tree.

| Pin | Roots | Local modules | Caller modules | Invocation lines | Alias29RvTactic reached |
|---|---|---:|---:|---:|---|
| e1c68838ba | SignLogCompleteAssembly2752 | 10,866 | 219 | 1,060 | yes |
| 3281dac22a | SignLogCompleteAssembly2752 | 10,865 | 0 | 0 | no |
| 1aac672a7d | CertificateReduced, Images, signer | 14,616 | 0 | 0 | no |
| a3de52810c | CONTROL and ALT including Reader | 14,754 | 0 | 0 | no |

Across the whole source tree, the pilot pin 9c791a4b49 and
the parent of 3281dac22a both have 235 callers with 1,173
invocation lines. After materialization, 16 files with 113
invocations remain at each of the last three pins. None of
those files is in the corresponding local import closure.

The historical macOS timing evidence is partial. The following
measurements use Cedar's RT-05 pilot and full logs at 9c791a4b49,
described in the #558 handoff. The wrapper used `/usr/bin/time -lp`
with `-Ddebug.skipKernelTC=false`. Pair each Checking line with
its real seconds and maximum resident set size, excluding the
failed Alias29Blocks invocation. The pilot timings JSON gives
1,898.34 s wall time for 19 compiled modules with no cache hits.
Across both runs the 309 distinct successful invocations sum
to 15,185.28 s of rounded per-process real times. The largest
per-process RSS was 8,950,136,832 B in Uniform2754V5.

Only five caller modules completed, summing to 410.26 s with
a peak of 3,142,746,112 B in FoldRoundCode. Alias29RvTactic
itself took 92.96 s and 3,002,400,768 B. The full run stopped
at the unsolved unpack equality in Alias29Blocks.hotWords.
The remaining 230 historical callers have no measurements
from this sweep. The script replays source counts only.
Neither those counts nor the pilot measures the current
materialized declarations' kernel cost or Linux memory use.

The module names still matter. Both current traversals include
all 219 former signer callers. On a3de52810c the Reader probe
for ReaderPopulation2752, ReaderGridPPop2752, ReaderPopSuppliers2752
and Uniform2752ReaderGrid reaches 37 of them. For the remaining
182, remove any module imported transitively by another in
that set. The replay prints the resulting 24 roots and measures
2,178 local modules in their combined closure. This is an
import-based probe plan. A cache hit gives no fresh timing.
