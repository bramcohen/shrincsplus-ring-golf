# Retained price brings Fusion and Chain into the closure

**Keep the Fusion port, the Rim suppliers and the Chain histograms.**
The three security roots used for [historical reach](SPortReach2752.md)
take the retained estimate as an input. The proposed proof of that
estimate changes reach. This corrects the earlier deferral.

## One additional root

At 1c37db3f2, SecurityBands2752 line 25 asks for

```lean
(∑ i : Fin 26, Ordinary2754.retainedAt i) ≤ 1136 + 123/1000
```

The [retained assembly](../../src/Uniform2752RetainAssembly.lean)
has blob 436ccce2298c37ae12d0c0d6d51b1198d9d427eb, the same as the
selected supplier at 19424381b. Its retainOfCommon proves this
conclusion given CommonPairRows and a terminal inequality. Both
remain hypotheses. Trace only this declaration, without assuming
every module import or every open command contributes.

| Module after Uniform2752 | References along the proof |
|---|---|
| RetainAssembly | retainOfCommon → retainOfCommonBudget |
| LocalFourM1 | retain_natural |
| LocalFourNatural | actualFour_total → four_total_at_four → four_at_natural_four |
| LocalFourJoint | fourCheck_joint → jointValid1 |
| LocalFourPure | tariffsFromRun1 → realized1 → onePair1 |
| LocalFourChecked | checked1 |
| LocalFourCharges | chargesBound1 → terminalBest1 |

Continue under Uniform2754 through ChainRimPanel.terminal,
ChainRimAccepted.exactNet, ChainRimAccepted.finalPrice and
RimArithmeticFusionCompleted34.completed34. The last use occurs
at line 14 in ChainRimAccepted. Independently, retainOfCommon uses
CommonPairRows, then RetainLateRates.commonPairRow which references
ChainRimBooks.shelf and ChainRimHistU16B8N1.catalogue at lines
124 and 125. Both paths use declaration parents. Neither requires
the older surveyTotal argument or an open command.

## Counts and port decision

Starting at that one root reaches 61106 distinct module and name
pairs in 1772 modules by recorded references. Of these modules,
1316 had no survivors at the conditional roots. Their original
whole files total 360732765 B, including 540 RimArithmeticFusion
files at 327988945 B and 48 ChainRimHist files at 923757 B.
These raw input sizes measure exposure. They are neither live
declaration bytes nor additions to the replacement forecast.

Now project the necessary imports in [S](SPorts2752.md).
For each seed, visit each reachable module once and intersect
with each batch's **target** column. This is a build dependency
test, distinct from the reference trace above.

| Seed | Rim of 108 | Fusion of 620 | Chain of 72 |
|---|---:|---:|---:|
| ShrinkTrimComplete2752 | 106 | 619 | 0 |
| Uniform2754ChainRimAccepted | 107 | 620 | 0 |
| Uniform2754ChainRimBooks | 0 | 0 | 49 |

Only HighSourceOrbitPrices is outside the Accepted subtest among
Rim targets. Keep it for the full S graph via HighSourceOrbitSpare.
Stage Rim suppliers before Fusion, then test Accepted. The 49 Chain
files consist of ShrinkHist2752, ChainRimBooks, nine Hist callers
and 38 Bins suppliers. They are also exactly the Chain subset obtained
by taking every original Chain target in the reference trace as a
seed. The other 23 may have different clients. Do not infer their
absence from a single extra root.

## Reproduction

Run [RetainReach2752.py](scripts/RetainReach2752.py) with python3 -I -B
on the SPortReach input directory including graph.tsv and
provenance/{rim,fusion,chain}.tsv. Append the two frozen index
tables ilean_map.tsv and il.tsv, with tab-separated module, source and
recorded .ilean path. These are the 10195 old and 5255 written module
inventories respectively. Alternatively supply the frozen single-trace
in that directory. The generator visits explicit parent references
in recorded order, breadth first, emitting module, name, first parent
module, first parent name and one-based use line. The trace SHA256 is
`31bd86cf0710bddb799014b3062e29bb83b9f741a685636490ff505dc51d1d3a`.
The Chain subset in original row order with header has SHA256
`ef0ac79584df3960998f4558de2e95569f70f459db7d4cdc8e3443ee71a661a7`.

The calculation reads existing reference records. It does not infer
unrecorded implicit uses, prove that every referenced declaration
survives optimization, or check the proposed Lean replacements.
No signer input is needed for these two positive paths. The separate
[syntax scan](SyntaxReach2752.md) includes the recovered historical
signer blob. No negative reach claim is made for the signer.
