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
