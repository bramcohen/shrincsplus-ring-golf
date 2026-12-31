# Integration map for the 1808251-byte snapshot

Use PilotPrice2752 at 8206259d116eb65e7321e240890e3383df2090a7.
From the int3 checkout run the script below, passing the directory
containing that revision's PilotPrice2752.py, ForecastSplit2752.py
and RouteTen2752.py, the pack41 members TSV and the two manifest
directories including the generated probe and extra sources.

```
python3 -I -B docs/reduction/scripts/SwapMap2752.py PILOTDIR MEMBERS INT3M INT3N
```

The walk verifies the inventory SHA256 values against d567274d44 or
the extra sources, checks reachability from the two probes and
numbers the 41 roots in sorted order. Every group lists its source
revision, root numbers, direct file count, helper count, raw cut,
affected module count, bytes per affected module, old theorem count,
unmatched names, unresolved imports and first member. Subsequent lines
list all members, helpers, external direct callers and names to review.
Group by exact root set and supplier revision. Each trial includes
new import dependencies and checks acyclicity. Cost is the union
of reverse closures plus new modules. Neither extras shared between
trials nor overlaps in rebuilds may be counted twice when combining.

| Classification | Files | B bytes |
|---|---:|---:|
| Name present in int3 | 311 | 619132 |
| New helper reached from a swap | 62 | 111397 |
| No int3 path via these replacements | 236 | 1077722 |

The direct files currently occupy 5053914 raw bytes. The difference
from the forecast is not an additional forecast saving. In particular
the newer D1 and RetainedArithmetic work belongs to the unattached set.
Do not add those suppliers to int3 until their callers are identified.

There are 39 groups. All resolve imports on the inventory including
its external names. Thirty pass the initial theorem header comparison.
This compares named theorem and lemma statements in each original
file, with the ExactReadout expansion from SwapOne2752. A changed
definition, scope, instance or parsing context still needs checking
in Lean. Nine groups require separate review for moved, retired or
changed names. Do not assume all reported names are used by callers.

## Queue order

Start with SwapOne2752. Review the highest ratio held group next,
the 82 Product rank modules at 2e6db970a (170516 bytes, 86 modules
including two new helpers). Then examine Tops at e28834a6e (42775
over 29, seven changed names) and EBankDefs (603268 over 759).
Continue by decreasing bytes per affected module, starting with
Load15 and related stages, SignImage, the eight Diff files and the
Alias29Check stages. Hold any group with unresolved caller references
and skip nonpositive cuts unless required by an accepted swap.

## Rank slices

The 622 flagged names consist of 368 foldK statements, 253 grpK
statements and RankCert.fullSlicesHold. The first two families are
internal to the replaced rank proofs. Their only external callers
on the inventory are the two Security roots through the slices file,
and neither root mentions either family. The last statement and the
Fact instance move unchanged to the imported Uniform2752ProductRankPaid.
All 42 direct dependencies outside this group have the same file content
at the supplier and int3 revisions. The public result
SecurityInputsNarrow.security_inputs_certified is unchanged.

For a list of batches xs, Run f T i j xs states that folding f over
xs.flatten from T i gives T j. The empty list leaves its input fixed.
For a leading batch use its checked checkpoint equality, then the
induction hypothesis on the remaining batches. Two adjacent runs join
by flatten_append and foldl_append, substituting their common checkpoint.
At the final index the readout is the original packed state. Keep
every group decision and the original checkFromStoreK and sliceK
conclusions. In particular the first slice still exports
`theorem sliceK_0_0 : checkShapeSlice 0 0 0 8 = true`. The assembled
claim is `theorem RankCert.fullSlicesHold : RankCert.FullSlicesHold`.
Recheck all 21 slices and the original aggregator.

## Isolated S01 on int3

Use d567274d446ca8cf5e1454e2cc4c305627e170eb as parent.
Apply the argument above only to the Uniform2752FinalPProductRankCertK_0_0 group.
The reference change is b303e65d5. Keep unrelated suppliers at
the parent revision. Probe the 2 roots of the 41-root
inventory whose original imports reach the replaced files.
Count each helper once in the union. No timing credit is assumed.
