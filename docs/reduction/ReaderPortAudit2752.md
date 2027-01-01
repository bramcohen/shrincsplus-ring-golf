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

## First published tips

The strict default reports the differences below. For the coordinated
integration run, use `--coordinated` on both profile and width. This
requires exactly the same ClosedProfile to Profile substitution on
both sides. Use `--retain-cells` for the temporary scalar split exception.
Each optional `--supplier REV` counts only names in both that revision's
source inventory and its Lake globs. Check supplier contents separately.

* Profile 2af9b43d8778163d786163faee96e1440eb182eb passes all 40 rows
  with the coordinated change on lines 8–39. All 14 affected files
  match byte for byte after the substitution. A lexical scan of the
  18 Profile17 and Profile28 B7 and B9 files, including the four L and W
  files, found 46 distinct column-one declaration names qualified by
  their namespaces and no repeats. Width adds no namespace header in
  these four namespaces. This scan cannot exclude elaboration errors.
* Width e6368586a97723b0c9537e323794a23c1938072f matches all 704 rows
  with the same change on lines 35–694. The profile tip supplies 397
  of 420 references missing in isolation. Remaining needs the high
  schedule and each of the 22 Done files needs RaisedPrice.
* Product 06edbfa74120a6f9eeb05b08af9955883157f93e copies 97 files
  exactly. Lines 93 and 95 retain main CellsC and CellsE for the
  separate scalar split. They pass only with that explicit allowance.

All three respect path scope, Lake membership and the signer pins.
The retained cells are compared to their full main blobs. No signature
difference was found for the actual copies apart from the qualification
change described above.

## Integration and compile fix

The coordinated rename is an accepted compile fix. Existing main callers
use Profile, including Run7 through Run28 Done and the 28B7 and 28B9 L
and W modules. The coordinated checker now also scans all tracked Lean
files for any occurrence of ClosedProfile. None was present on baseline,
the initial profile, width or product tips, or the integration tip below.

Use GROUP=profile+width+q6 with `--coordinated` for integration
343da9ecbaa7ece13de16f0ec5c4c50990f87276. The combined check accepts
the union of these paths and compares each file to its own manifest.
All 749 rows in 256 targets match, including all four Q6 files.
All 397 profile references now have suppliers. The only open names
at this revision are the high schedule and RaisedPrice, 23 uses total.

## Review and alias integration

At bfbbe5383907729d046516b0179ff304c574e4c8 run the coordinated check
with GROUP=profile+width+q6+alias+review. Selecting review adds the six
recovered targets. All runs independently verify the 26 historical pairs
and keep SignLogCode2752 absent. All 886 rows across 337 files match.
The recovered RaisedPrice resolves the 22 Done references. The only
remaining missing name directly in these 337 files is the high schedule
in Uniform2754Remaining. This says nothing about transitive dependencies
through other files on main.

The checker also accepts chain, fusion, outside and rim for later
integration revisions. The no-tip preflight with all twelve lists
and the coordinated compile fix verifies 2850 rows in 1659 targets.
That projection uses the listed product sources. The temporary Cells
exception applies only to delivered trees that still contain main's
two blobs. All projected local names in the targeted files have suppliers.
No integrated build or completed twelve-list delivery is implied.

## Further supplier checks

The coordinated mode follows the updated SPorts2752.md on main at
7eb47ddeb. For rim it removes only the ClosedAB, ClosedBanks or
ClosedTables namespace and end suffixes at pinned lines 15–27 and
44–46. This preserves Reduced and leaves EndExact78Closed2752 alone.
For fusion it changes only the reference to completed34_by_rows.2
in ChainRimAccepted. Strict mode still flags these extra edits.

* The rim+fusion tip e781fbca82732c97397cae7aae9c528a2d27a656 passes
  all 1312 rows in 728 files with the coordinated option.
* Outside e85aa9f81fa17b4b5b00b0e8e949add63bbe0091 passes all 30 rows,
  including the exact ShrinkFieldTags2752 needed by small.
* With outside added to the prior integration scope, revision
  f480d41e26707500e8d8d0ca9d27c11e183e5109 matches 916 rows in 365 files.
  Only the direct high schedule reference is still missing.
* Chain ddc0c08df48441a28386bf4645e1d006e87db718 differs in 19 files.
  Lines 11–15 and 19 change the proposal code or remove elaborators.
  Line 11 adds an allFront22 definition. Other differences on lines
  17, 59–96, 98 and 101 are added axiom reports. The checker continues
  to flag these differences.

## High and small delivery

Both ports start at cee444f0abf4f09f2509f38dac20fcf8d441ef0a.
Use that revision with `--main` to reproduce each check. Scope
includes only the targets and the sorted Lake glob additions.

| Group | Revision | Rows | Exact copies | Import edits by file | Direct roots |
|---|---|---:|---:|---:|---:|
| high | cd37e839801f1dee6f5641b8bc59468b7136750b | 343 | 343 − 27 = 316 | 27 | 31 |
| small+fieldtags | 27636d24dd704bd1b4e306e52e0569cdbe1c3090 | 81 | 37 | 16 | 15 |

Both pass the checker, including all source hashes, byte comparisons,
scope, Lake and static name checks. In small+fieldtags the only extra
row is outside line 2. Its blob agrees with the outside port. High
retains the original trailing space at PairedHighBoundary line 9.
For each port leanscan reported zero on all targets and phantom.py
reported no phantom names in a Git view containing only the base
and port. Adding the high tip via `--supplier` to the previous
916-row check resolves the outstanding schedule name.

The roots here are target modules with no direct import from another
target in that port. Each list went to the build queue under porthigh21
or portsmall21. These are static results pending build and axiom reports.
There is no incremental resource claim.

### Axiom probe coverage

For the newly added files, compare the column-one theorem and lemma names
with the same files' axiom print commands. High has 901 such declarations
and 877 commands. The 24 remaining names belong to Boundary, Budget, Caps,
Menu, Probe, Starts and Terminal in the PairedHigh family. The separate
probe child e2353d8a64ca659e95b9d75072074f1bd64cf9a1 supplies those
commands in Uniform2754PairedHighAxiomProbe. It leaves the port sources
untouched. The replacement submission porthigh21ax includes all 31
original roots and that probe. The original porthigh21 was withdrawn.
Small has 141 such declarations and 141 matching commands. This inventory
counts commands and leaves actual axiom lists to queue output.

### W21.114 follow-up on the Direct timeout

The reported Int3i timeout for Uniform2754PairedHighDirect took
3600.09 seconds and left no artifact. The SHA256
`cc27fabea81052fea8ba6735eb4b93742bcebac8bb7864c72c95c73c79b9df82`
matches both the pilot 6ecfcaa1c and the port cd37e8398. The pilot queue
entries highwords1 and highwords2 both have withdrawal markers. Neither
provides a successful timing or an axiom report for the word comparisons.

Against the 24,510-byte recovered Uniform2754PairedHighKernel with SHA256
`597b9a907acaef71ed0b4601a16ec8ae1f10a72b921a4187149fa8ce506879e7`,
the diff adds the fold import, moves two definitions after their input
functions and replaces both literal words by eval%, dropping a blank line.
The line length differences are 11,453 bytes for z11 and 11,452 for z10.
Replacing Direct wholesale by the old contents at the Direct filename
would add 22,879 bytes while the shared fold stays live. Gen uses it for
eleven more calls and MediumGen for thirteen. No separate timing isolates
either Direct word. Which change to test remains a decision for the lead.
All byte differences here are hypothetical raw source differences.
The audit makes no source change and claims no resource saving.

### Int3k static replay at e2ef9d410

The nine-group coordinated check through product counted 1,438 rows,
5,473 source signatures and zero interim retained Cells files. CellsC is
the eight-import wrapper matching its manifest. The 31 diagnostics are
fully accounted for by the following differences.

* Two Tops files, the GatherCache document and source and its glob account
  for five.
* All 24 GatherQuad hash differences match f2786807e exactly after replacing
  `import ShrinkGather2752` with `import GatherCache2752` and
  `eval% gatherData` with `eval% gatherCached`.
* The ShrinkMaskColumns hash and seven-to-seven signature diagnostic
  account for two. Replacing all 15 occurrences of ℕ by Nat in 07cc29e1
  reproduces e2ef9d410 byte for byte.

PairedHigh sources and ShrinkHighWords are unchanged from cd37e8398.
Running the pilot generator from 315d20a4c on the recovered Kernel, Run
and MediumRun reproduces Direct, Gen and MediumGen byte for byte. This
checks source provenance only. It leaves the Direct timeout open.
