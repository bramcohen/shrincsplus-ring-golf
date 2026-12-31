# Static batch one port audit

Run from the Git root with the five pinned TSVs in BATCH1, sibling
batch2/review.tsv, raw generated files in WIDTH, recovered inputs in PRIVATE
and the recorded commits present locally.

```sh
python3 -I -B tools/check_port_batch.py "$BATCH1" "$GROUP" "$TIP" \
  --generated "$WIDTH" --recovered "$PRIVATE" --verbose
```

Omit TIP to preflight just the manifest projection on frozen main
1c37db3f2295bb15074ce1b23556db22157264b1. Use --main with a newer
upstream to calculate the scope fork for a later branch. The original
mainBlob pins stay frozen. A zero exit with a tip requires all rows to
match. Diagnostics use one-based TSV lines including the header.

Check source Git hashes before applying the import substitutions and
Done namespace export from [the handoff](SPorts2752.md). Compare every
output byte and adjust the size forecast for the shortened names. Any
extra edit fails, even in a proof body. The lexical theorem and definition
header comparison on existing files is diagnostic. The full byte check
also covers syntax the header scanner misses. Inspect first-parent path
changes, final tree changes and Lake glob membership. Compare textual
import names in target files with tracked local module names, exempting
the external roots listed in the script. This does not resolve packages
or elaborate Lean. Queue builds remain necessary.

## Reference results

All 1266 rows across 746 files match the input pins and adjusted lengths.
Profile, high and product have no unresolved local names in isolation.
Width needs 397 profile references, one high reference and 22 references
to Uniform2754PairedLowRaisedPrice. Small line 52 requires ShrinkFieldTags2752.
The last two suppliers are outside the five manifests.

The review TSV contains 26 RECONCILE pairs, six separate RECOVER inputs
and a historical ADD for SignLogCode2752. All input pins match.
Six historical pairs differ in lexical signatures at lines 18, 20, 23,
25, 26 and 27. For example Images2752 on main uses 72816 signer bytes
and 190664 total, compared with 72984 and 190832 historically. Require all
26 current main blobs and the absence of SignLogCode2752 on each port.
Check the six recovered hashes even when the files are outside this batch.
This audit claims no resource saving or build result.
