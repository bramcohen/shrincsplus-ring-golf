# Additional name shortening after S2

RS-17 measures a second pass over the emitted files. The original R1
already shortens many identifiers. The source pin is
`561069c34debdb36deebb6ee699de37850895de3`, the root
`Uniform2752CertificateReduced`, and the packer
`17953096b66545ace60eec520c5f2be8699db627`.
Use the command in SizeShakeAudit2752 with this source pin. Then run

```sh
python3 -IB docs/reduction/scripts/size_names_2752.py \
  "$PACKER" "$OUTPUT/venue" "$OUTPUT/short"
python3 -EB "$VENUE/verifier/check_submission.py" "$OUTPUT/short"
```

## Method and limits

Count identifier tokens in the emitted Lean files. Select uppercase
namespace components and theorem or lemma names with at least four
characters and two occurrences. Freeze keywords, the packer's
external namespaces, import paths, quoted identifiers, names in the
root signature, Solution.lean, and selected command and declaration
contexts. Within each class, assign short names in decreasing order of
frequency, excluding identifiers already used. Recompute the output
size and compare it with the sum of frequency times name-length change.

The root comparison starts at the theorem keyword and includes the
assignment after the complete certificate proposition. In particular,
a local assignment inside a hypothesis does not terminate the comparison.
The script checks that exactly one such declaration is present, its
matched text is identical, and the entire Solution.lean is unchanged.

**CONDITIONAL.** This is an experimental upper estimate of what these
particular renames could save after integration. A lexical renamer
cannot distinguish every local name, external reference or overloaded
field. Equal statement bytes do not establish that elaboration resolves
the same constants. This pass needs a kernel-on rebuild and the venue
comparator before it can be used. It does not coalesce headers.

## Baseline

The repack measured 54,093,672 B, 681 venue entries, and SHA-256
`77f999e73014f22530d7f140e109e5b237a8aa9973993fca0ddf652757e7ed34`.
It explicitly names `Uniform2752Certificate2752.certificate_reduced`
in the venue wrapper. The 10 B difference from the 54,093,662 B
RS-09 reference matches the difference between that 46-byte
name and the 36-byte packer default
`Alias29.U2752.images2752_certificate`. This explains the size
difference arithmetically. No identity claim about the other files
in the two runs is needed for this paired experiment.

## Measured name-only change

The two token counts below are numbers of distinct names. Savings
are measured in UTF-8 bytes by both the replacement counts and
a full filesystem sum.

| Class | Names | Bytes removed |
|---|---:|---:|
| Namespace components | 212 | 285,748 |
| Theorem and lemma names | 2,413 | 184,961 |
| Total | 2,625 | 470,709 |

The resulting tree measures **53,622,963 B**, still **20,068,531 B**
above the 33,554,432 B limit. The two 827-byte root statements compare
byte-for-byte equal with SHA-256
`86ee9a40a811ed2a0a458ca71abfb70936fbf44eb8510300791019524d2f3eca`.
Separate cmp checks confirm identical Solution.lean and claim.json.
The pinned source checker reported 681 entries and only the size
error on both trees. That result does not check proof elaboration.

## Interaction with adjacent opens

To measure both passes on the same inputs, first use
`pack_adjacent_opens.py` from
`9205c7fd7d1d9b9fcaf1932fdba3751bb3fec5a1` (PR #650). Supply the
unmodified S2 venue tree, the S2 summary JSON and a new directory.
Use that output instead of the venue tree as the input to the
name-shortening command. Check the combined result with the pinned
checker. This ordering keeps the RS-18 root exclusions fixed.

The first pass merged 12,920 plain open commands across 329 files
and measured 54,029,072 B. The SHA-256 reported by the open-command
script was
`586f1722eb577b96c8cf179d4ace657a9bd1bea10d3cad0668691ca1db6365be`.

The name pass again removed 470,709 B. On this revision the two
savings add to 535,309 B. The checker measured **53,558,363 B**,
681 entries, and only the size error, **20,003,931 B over**.
The root statement retained the same length and hash as above.
Both Solution.lean and claim.json matched the original by cmp.
This is a measurement of the combined output, with the same kernel
and comparator gaps as for the name pass alone.
