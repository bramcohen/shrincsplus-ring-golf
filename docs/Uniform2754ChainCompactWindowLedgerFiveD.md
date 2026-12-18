# Complete ordinary five-site replay

The ordinary forecast is **1994.654802944 μG** across all 25 loads and all three widths, including the two first-slot reserves. Lower is better. This supersedes FiveC and does not use any interpolated mixed charge. It is a numerical estimate, conditional on the model and transfer hypotheses below.

## Scope and comparison

Keep all residual charges unchanged. Keep the caller's single allowance for numerical omissions in the direct family. Replace the size-three ordinary account at j=19,23,25,26,27 (positive transfer t=20,24,26,27,28) with the complete direct quote. This choice is independent of the sampled history. In particular, no ordinary middle test on an unreplaced index is later than 33. The change applies to all widths and all loads, including the small loads. It does not remove any late post test on the other j.

| Disjoint bill | μG |
|---|---:|
| Retained cells with no paid middle term | 1062.816165063 |
| Retained cells with a paid middle term | 527.063255614 |
| 375 direct substitutions | 341.797291548 |
| Full degree-tail allowances, once per load | 0.150624253 |
| Auxiliary 1/128 exposure reserve | 15.346975144 |
| Full dormant 25/1024 reserve | 47.480491322 |
| **Total** | **1994.654802944** |

The same computation without substitution costs 2162.369071786. The net improvement is 167.714268842. Replacing the stop rule by plain direct coefficients at all five dates costs 2234.999826466 total. These are alternatives, not additive charges. The separate comparison with the C projection is -4.929251257.

No credit from a previous signed reduction is in this calculation. The dormant reserve and degree-tail allowance are paid even for removed histories. A separate explicit first-slot transfer in FeesD.csv would reduce the dormant reserve to 13.175838293 and save 34.304653029. Its own degree-tail allowance is already included in that smaller amount. That optional reduction is excluded from the total above.

## Reproduction and audit

All local file names use the prefix Uniform2754ChainCompactWindowLedger. To reproduce the main table from stored inputs, run in trade2755 with fresh temporary output.

    L=Uniform2754ChainCompactWindowLedger
    out=$(mktemp -d)
    python3 -B ${L}FiveFull.py ${L}ThreeBooksD.csv "$out/check.csv"
    cmp "$out/check.csv" ${L}FiveFullD.csv

FiveFull.py uses only ThreeBroad.txt, the updated prior in ThreePrior.txt, the plain and stop direct prices in ThreeGain.csv, the mixed prices and per-load degree-tail fees in ThreeBooksD.csv, and the synthetic and dormant columns of Corrections.csv. It requires exactly 80 eligible cells per load, 15 direct and 65 retained. It checks that the stop and reflected inputs agree on the selected cells, checks signs, and verifies the gross both by summing the split and by replacing the old terms. FiveCubic.md gives an independent integer check of all 375 direct components.

FiveD.csv and FiveCellsD.csv use the older ledger path with every measured row present. Each of the 25 five-site totals must match FiveFullD.csv. The historical low and high columns now agree because there are no pending loads. FiveCellsD records the actual choice before adding per-load reserves and the degree-tail fee. The feePerLoad column of ThreeBooksD is repeated for lookup and must be added once, never per cell. AnchorsD.csv includes unrelated historical sensitivity columns for compatibility. They play no role in FiveFullD.

To rebuild the raw replay, follow the environment and input setup of Accounting.md, FiveC.md, Speed.md and Restore.md. Rebuild full A,D,E for q=14,16,18,20,22,24,26 using LiftedSweep.py. Use Fast.py on the remaining loads. Its fused J evaluates A−D before applying the common continuation, then adds E separately. The small loads q=4,5,6,7 use the entire degree range even in Fast. The other 14 loads with a degree cutoff pay the whole omitted-degree allowance. The release script verifies all 6,000 orientation cells for both J and E and checks that the independently reported scalar matches each group. It writes only new files.

    python3 -B ${L}FivePublish.py /tmp "$out" D
    cmp "$out/${L}FiveFullD.csv" ${L}FiveFullD.csv

## Remaining mathematical requirements

* The direct substitute must be valid for the complete positive size-three account with the stop coefficients. The carrier proof, physical prefix and continuation comparison, and the caller's direct-family omission charges are required. Matching two arithmetic implementations cannot replace this.
* The surviving terms need the leaver-first assignment, true prescribed departure times, the prior tariff, and the positive expansion of the transfer. For each label an excess departure can be debited only once. Preserve the endpoint ordering and erase the label before reusing a marker, as in Mixed.md.
* The high prices remain conditional on the middle and post local comparisons, marker and grant constraints, and admissible terminal transfers. This replay removes interpolation of their cost, without proving those prices physically sufficient. The auxiliary upper charges are the conservative choices in ForecastA.md and Restore.md.
* Apply the degree cap to a common positive support on the linear physical charges. The omission envelope in Speed.md is a comparison on that support. Do not compare exponents of two affine upper prices as if they were linear. The exact comparisons in Checks.md apply only to their stated local formulas.
* Floating point cancellation, table rounding and the full interpretation in Lean remain to be certified.
