# Five dates for direct triple pricing, projection C

This prices the ordinary branch only, in μG. Smaller is better. All files named here take the prefix Uniform2754ChainCompactWindowLedger. This forecast uses independent-helper calculations and the assumptions of the positive direct transfer. The numerical fits do not certify those assumptions, the terminal comparison or numerical rounding in Lean.

## Proposed split

Use the complete size-three direct quote at the five failure indices j=19,23,25,26,27, all 25 loads and three widths. The positive prefix script uses site dates t=j+1, namely 20,24,26,27,28. This is a fixed choice before observing a history. Keep **all** residual terms and the rest of the schedule unchanged. The direct family's omission charges are the caller's responsibility, once for the family. Do not add an extra omission charge for each of the 375 cells here.

This removes the need to produce ordinary middle prices at j+9 beyond 33. In particular the old j=27 endpoint with three debit times and the specials at 34, 35 and 36 are absent from the retained middle. The late post logic remains. A separate residual proof may still require these cases. The transfer must remain separated by width, load and index until the replacement is made.

| Choice | Ordinary charge, μG |
|---|---:|
| Broad schedule without substitutions | 2163.055067 |
| Three sites 20, 24, 28 with stop | 1991.349857 |
| Five sites with stop | 1999.584054 |
| Five sites, low and high scenarios | 1989.559838 to 2006.641574 |
| Two sites 24, 28 without stop or reflection | 2106.407859 |
| Five sites without stop or reflection | 2239.929078 |

Three sites improve by 8.234197 relative to five but preserve special middle cases. Plain, reflected and stop are alternative carrier prescriptions. Reflected and stop agree cell by cell at m=3. For the five-site choice use the no-penalty stop rule only with its justification. Gross, primary and secondary reductions may not be combined with this charge. This is the gross route. It uses neither a signed credit nor a replacement based on estimated gain at a particular site.

## Calculation

* For every (q,u,j) the disjoint direct-only prior quote is the cap-two gross. The remaining no-middle charge is the legacy prior plus compensation applied to post terms with broad exposure beginning at j, together with the difference between no-post terms with and without the special activation and auxiliary constants. ThreeBroad.py checks the three constituent totals against Compat at each load. These 2,000 cells are all computed. Prior change uses the measured arrays in ThreeCredits.csv, which also contains information for the separate conditional comparisons. The Five program reads only priorUpdated and gross from that file.
* Recovered mixed cells divide out the common pinned orientation multiplier, then sum only eligible orientations. ThreeBooks.py verifies every recovered sum against the independently reported ordinary scalar. For a completed replay a replaced cell loses the entire mixed and nonmixed price and receives the direct price instead. Degree-tail guards are still paid in full, once per load. For a pending replay the substitution removes only the original ordinary mixed charge at that date, computed as old gross minus the original nonmixed amount. The entire projected uplift for that load, including the earlier compensation, is retained. This does not use a presumed extra saving at a replaced date.
* In C, 10 loads have actual mixed replays. The 15 pending loads contribute 45.522120 through interpolation of the mixed excess. Neighboring-ratio scenarios are sensitivities rather than proved uncertainty bounds. Retained nonmixed is 1062.816165, retained mixed on the above bases 485.566464, direct charges 341.797292, and the extra mixed terms 46.576667. These are followed by the complete 62.827466 synthetic and deposited-constant reserves from A. No assumption that they are shrinkable is needed here. Every one of the direct quotes includes 1025/1024. Per-integer-row additive rounding is not certified.
* ThreeGain.csv is a separate diagnostic, using the unweighted old mixed and no-middle bills with only the prior-only shift inserted. The per-cell minima there would save 200.46048 gross, 143.45679 after unweighted prior and active reductions, or 104.39527 on the secondary alternative. This is not how the fixed five-date charge was calculated. Do not subtract those numbers from FiveC.csv. The header diagnostic in ThreeCompare.py refers to pinned orientation prices only. It is not a valid replacement for the residual claim.

## Recheck the frozen aggregate

    L=Uniform2754ChainCompactWindowLedger
    python3 -B ${L}Five.py ${L}AnchorsC.csv ${L}ThreeBooksC.csv /tmp/checkC.csv /tmp/cellsC.csv
    cmp /tmp/checkC.csv ${L}FiveC.csv
    cmp /tmp/cellsC.csv ${L}FiveCellsC.csv

Dependencies for this recheck are Forecast.py, Bill.py, Bill.csv, Corrections.csv, Accounting.csv, ThreeGain.csv, ThreeCredits.csv, ThreeBroad.txt and ThreeOld.csv. The mixed replay input and dates stay frozen. A new pair of files from Coverage.py and ThreeBooks.py updates the estimate without changing C. In the per-cell file nonmixed and mixed exclude the load-wide additions. For a row with a direct charge the use column equals that charge. Otherwise it is the sum of the first two.

## Rebuild from numerical inputs

Use the environment and raw data from Accounting.md and Speed.md. Three.py reads the positive prefix data of ChainResidualCompare, the per-load padded tables and the stop coefficient file from the carrier work. It writes only to its new private directory. The parser checks the counts of input vectors and the nonnegative returned sums. For a fresh complete run use the following commands with a previously unused output directory.

    mkdir "$out"
    python3 -B ${L}Three.py "$out/parts" {4..28}
    python3 -B ${L}ThreePrior.py {28..4} > "$out/prior.txt"
    python3 -B ${L}ThreeCredits.py "$out/credits.csv" {28..4}
    python3 -B ${L}ThreeGain.py "$out/parts" "$out/prior.txt" "$out/credits.csv" "$out/gain.csv"
    for q in {28..4}; do python3 -B ${L}ThreeBroad.py "$q"; done > "$out/broad.txt"
    python3 -B ${L}ThreeOld.py "$out/old.csv"
    python3 -B ${L}Coverage.py /tmp "$out/anchors.csv"
    python3 -B ${L}ThreeBooks.py /tmp "$out/mixed.csv"

ThreeQueue.py can instead collect progressively generated raw inputs. ThreeCompare.py and ThreeCredits.py use the original 16-stride orientation multiplier before summing only the ordinary orientations. The separate newer ThreeBooks.py uses the 8/16 stride convention in the revised replay and checks against each ordinary total.
