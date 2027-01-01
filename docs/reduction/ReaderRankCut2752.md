# Keep the narrow rank proof and its shared lemmas

W21.45 proposes a conditional 96000 B reduction at zero μG and
zero CPU credit. Risk is medium. The scope is S with the narrow
consumer only. The relevant public boundary in StepsR.Narrow,
under the opens of Uniform2752FinalPProductRootCostV5N, is

```lean
variable [Fact (RankStepHoldsNarrow sharedEBank)]

theorem rootCostV_chosen (k : Fin 3) (i : Fin 28) (h : Columns.chosen k i) :
    Columns.RootCostV k i :=
  rootCostV_product k i (Columns.chosen_not_aligned h)
```

This declaration already exists. SecurityInputsNarrow applies
External.Strong2754P.Narrow.security_images2752_rankStep. Its proof
supplies the displayed family to security_images2752_rootCostV.
The type of this argument needs only the chosen cell bound.
Keep the existing narrow rank discharge and the same hypotheses
on the reader, the two bills and the keygen floor.

## Deletion argument

Retain every N declaration. For the old versions in the parent
StepsR namespace, drop exactly those theorem and def declarations
whose basename also occurs in the corresponding N file, along
with their own axiom reports. The prefix below is
Uniform2752FinalPProduct. Preserve all other declarations and
reports, including those for earlier steps. Move or retain the
shared commands needed to elaborate them.

| Suffix | Omit | Keep among theorem and def | Counted B |
|---|---:|---:|---:|
| StepsR6 | 1 | 0 | 52143 |
| StepsR7 | 6 | 0 | 48672 |
| StepsR8 | 7 | 2 | 25771 |
| RootCostV1 | 2 | 0 | 2160 |
| RootCostV2 | 21 | 42 | 4579 |
| RootCostV3 | 18 | 36 | 3934 |
| RootCostV4 | 1 | 22 | 731 |

For example deleting all of StepsR8 would break StepsR8N at
the rewrite with rootSet_piFinset_eq_coreSetFiber and
statusToMix_zero_eq_rsRoot. Keep both with their omit commands.
Keep every quota and bank equality in RootCostV2 and V3, plus
the fold, compact edge and offer calculations in V4. Keep
StepsR1 through R5. The old RootCostV5 dispatcher is outside S.
If retaining that dispatcher, this proposal does not apply.

For a sequence of already elaborated declarations, suppose the
surviving types and values refer only to earlier survivors and
the initial environment. Induct on their order. At each step all
constants in its typing derivation have the same types and bodies,
so the old derivation checks in the reduced environment. Apply
this to the narrow path without converting one rank hypothesis
to the other. Source elaboration could still select a deleted
constant implicitly. The lexical check below screens the premise,
and a queue trial must check the actual elaboration, including
the retained axiom reports and final security theorem.

## Reproduction and overlap

Run `python3 -I -B docs/reduction/scripts/ReaderRankCut2752.py SIZES`
on the S sizes.tsv identified in the script. The scan uses the
same source selection as ReaderLoadCut2752. It matches 8420 files,
8379 at exact size. After stripping comments it counts UTF-8 bytes
following the first declaration name through the indented body.
No header, initial name, import, blank line or print credit is
needed. This simple parser can miss generated names or unusual
formatting. Of the other files only the eight N files mention
these names or the two shared rewrites. No explicit StepsR
qualification of a dropped name occurs there. The retained
declaration bodies in the seven files pass the same screen.

Of 137990 B across 56 declarations, omit the last 9244 B from
the estimate to avoid any overlap with pruning individual cells
in 10.8.8. Hold back 25750 B on the remaining 128746 B for the
20 percent SS6 target in 10.8.17, plus 6996 B for other edits.
This leaves 96000 B. Reprice if global spacing, names, residual
proofs or SS6 consume more. Preserve rank slices and all EBank
comparisons. This estimate is independent of the legacy Load
trial. No local Lean or import check was performed.
