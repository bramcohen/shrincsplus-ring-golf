# Pack41 development pilot

Use the unminified low16 revision d80a687bb50a6b6507976c5ebc97a7ac68ca757b
with the forty-one int3m and int3n roots. Use the same supplemental
source directories as the build queue. Generate flat helper modules so
the queue can address each helper directly. This experiment retains
normal kernel checking.

Reproduce Pack41 grouping by dependency order, global effects,
external import profile and declaration conflicts. Keep parser providers
isolated. The ordinary limit is 64 members and 5000000 source bytes.
Use stable sorted inputs to topological order. Preserve the first
occurrence of each cross-group import. Each earlier member is wrapped
in an anonymous section with its remaining namespaces and sections
closed inside it. The last member has the ordinary file boundary.
Leave bodies including local notation, options, proofs and axiom
reports unchanged. Keep a map from each helper to its ordered members.

Pilot entry 519 has 50 entries in its dependency closure, covering 596
original modules. A successful queue result can test merging on this
subset only. Private names, syntax and interactions between declarations
from sibling modules still need validation on the full graph. In
particular, a helper containing unrelated heavyweight checks can exceed
the memory allowance even when each check passed separately.

## Reproduction

Run from the low16 tree with the four supplemental source directories
in queue order. The output directory must be empty. The optional JSON
index belongs outside it.

```sh
python3 -I -B generators/ReaderPack41.py "$out" "$recovered" "$unversioned" "$handover" "$excluded" --index "$index"
```

Pilot root ReaderPack41E519 covers 50 helpers, 596 members, 2299366
bytes and 1055 axiom report directives. The ordered member lists agree
with the raw Pack41 reference for all fifty entries. The digest below
is SHA256 over the concatenation in numeric entry order of each file's
lowercase SHA256, two spaces, the filename and a newline.

```
af08294ccebc1ac4ecd6e8d82e4ad736d94851aaa6909ebc132f4ebcfa5536d1
```

There is one exception to body preservation. In PrepaidD, CreditAudit
and History the scanner matches the substring extern in two binder
names. Rename external to hAliasCharge and externalMass to aliasChargeMass
including bound occurrences. This changes only entry 299. The scanner
reports zero hits after the rename. The pilot has no local notation
lines and therefore does not test that part of the full tree. The
generator retains those lines in their original member scope.

| Row | Evidence | Stage | Owner | Risk | Source | μG | Bytes | Seconds |
|---|---|---|---|---|---|---:|---:|---:|
| W21.211 | Pack41 pilot pending queue, no forecast credit | 2 | astra-w21 | high | ReaderPackPilot2752.md | 0 | 0 | 0 |

## Full mode

With --full, classify an anonymous instance colon as punctuation. This
avoids treating distinct anonymous instances as declarations named
with the colon. Entry 519 and all its dependencies are byte-identical
to the pilot. All 961 ordered groups match the raw Pack41 plan.

| Members | Helpers | Bytes | Occurrences of local notation | Axiom report directives |
|---:|---:|---:|---:|---:|
| 9683 | 961 | 408792316 | 743 | 20749 |

Full digest under the same convention

```
f1b44e7bead9fb93ebf70c2631a31ef26f42665388cd20b81776bf0d15d2e4e5
```

The full tree needs queue review before use. Of 77 scanner matches, 51
are in 28 isolated parser providers. The remaining 26 are in entries
112, 223, 252, 580, 585, 595, 608 and 624. Those are identifier
substrings relab and extern, including public theorem names. Preserve
the names and the original parser definitions pending review. The
full digest describes generated source, without a build result.

## Root reports

An independent body comparison against the int3m/n source inventory
with low16 overlaid finds all 9683 member bodies in order, allowing the
three documented binder edits. Of these, 9178 match the original flat
source SHA256, 488 are low16 files and 17 are nested sources. The
per-helper counts agree for all 33666 option commands, 743 local notation
commands and 20749 axiom reports. The 41 root files contribute 444 reports.

SecurityClose2752 is in ReaderPack41E960. Its four theorems have no
explicit axiom reports in the original file. To request these reports,
pass --full --report-probes with the path to a new directory separate
from the helper output. Use just one probe per queue run. The original
probe imports all 41 roots on low16. The packed probe imports the
17 corresponding helpers. Compare the output for the four fully
qualified names. Do not include the probes in submission size accounting.

| Probe | SHA256 |
|---|---|
| ReaderPack41OriginalReports.lean | 8e193dda34be60310b4a824f1c3ffa404dcf7f9cbfbc55fbb5f61f9287b06ffa |
| ReaderPack41PackedReports.lean | 4d4d9021ff6634230ac0f1dd667493153d6be3fdb737834e2bdbeeba75f41572 |

Source preservation alone does not establish successful elaboration,
axiom equality or timing. Those require queue results.

## Memory exposure in the full tree

At 20:51 UTC on 31 December, ten further unsplit low checks had
recorded peaks above 11 GiB on the int3m trace. The following groups
each have 64 members. Names omit Uniform2754PairedLowWidthRun and
Closed2752. These peaks are for individual original jobs.

| Entry | Checks | Peak bytes in order | Outcome |
|---|---|---|---|
| 256 | 17B8 | 11920621568 | success |
| 273 | 16B7,17B7,18B7,19B7 | 14930608128,16303865856,15019868160,15429271552 | success |
| 290 | 16B6,17B6,18B6,19B6 | 16785899520,18713493504,18598985728,16777691136 | abort |
| 354 | 15B6 | 16792420352 | abort |

Taking the union of predecessor sets in the Pack41 plan places all
four entries under 40 of the 41 roots, including SecurityClose2752
(881 helpers). Uniform2752HeavyBillParts (194 helpers) is the only
exception. The pilot avoids all four. These failures make a full
timing run risky even if the pilot passes. The branch retains low16
as requested. No sum of individual peaks is used to predict a packed
peak.

The 596 pilot originals all had cached entries in int3n. Int3m had
593 of them, also cached. No retained fresh successful log matched
both the original source SHA256 and trace for any of these members
at 20:40 UTC. Record pilot elapsed time separately from the aggregate
of process times. A matched speedup comparison requires cold originals.

## Self-contained archive for the VM pilot

Archive the tracked source tree and generator at this commit. Inside
the extracted tree, run the following with Python 3.10 or later.

```sh
python3 -I -B generators/ReaderPack41.py pilot --index members.json
```

This invocation uses no supplemental sources, Git, network or local
cache. The 32 pilot roots reach all 596 tracked modules. Restricting
the graph changes one topological tie in E013. Use the original order
SpillTail then PlayerPathCount and retain the full entry numbers.
The generator checks the pilot digest before reporting success.
Queue the 50 flat files in pilot with probe ReaderPack41E519. The
index is separate from that directory. Keep normal kernel checking.

## Low21 development tree

For bb78665fdc the default pilot remains the original E519 subtree
with the same digest. In full mode the same members occur in 50 groups
under E521 with changed numbering. The five later B6 aborts now have
split sources. The original 41 roots occupy 17 helpers, including
SecurityClose2752 in E962. This supersedes the low16 full measurements
above for this branch only.

| Members | Helpers | Bytes | Local notation | Axiom report directives |
|---:|---:|---:|---:|---:|
| 9823 | 963 | 408845295 | 743 | 20884 |

The full digest is
`6117a5f3a4b6e888036b09ef91017bc5af5d9590caa87f518a5a838e68754dfc`.
The original report probe is unchanged. The packed report probe has
SHA256 `f2d14f7220a2db30a8621a8846af02dfc9641ea60696b0b5071dedcf3481c88f`.
The full scanner still flags 77 lines. These require review before
a full run. Entry counts give no packed memory guarantee.

To transport the supplemental sources separately, add --export-extra
with a new directory to the full generation command. It copies only
the 669 supplemental sources used, 361725948 B in total. In sorted
module-name order their digest using the convention above is
`898ce93f5c1ec6d77cad7bfc9f7ce8ac5226a0456340065973010137b607a67c`.
Use the exported directory as the only supplemental source on the VM.

```sh
python3 -I -B generators/ReaderPack41.py full "$extra" --full --index members.json --report-probes reports
```

The archive-only pilot needs none of these supplemental files.
