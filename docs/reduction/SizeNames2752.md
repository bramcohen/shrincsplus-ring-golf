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
