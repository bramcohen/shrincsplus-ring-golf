# Direct price and product frontier across all loads

Use the physical comparison of DirectFineFront2752, independently
at each load. I uses the installed row, D uses DirectOpenSweep2752
and K uses the finer front count, including K=5 when h<6.
In particular K does not open the prefix. Each choice gives a
separate upper bound on that load's original physical sum.
Add the selected bounds then apply RetainSharedBudget2752, retaining
Walk and accounting for the separate correction once. A purchase
relative to the installed sum is additional to F in LowBillMix.
Never add D or another direct change on the same load.

The all-fine run sums to 1015.169468 μG, buying 1.404249 μG.
SHA256 of the 26 numerator lines with LF is
`87d42d085d99e8e5b1d2e4c85905fc9820c547dd1c7fab3410b5d70f934827c9`.

## Search

Start at (0,0). At each load append each of I,D,K and add that
choice's ceiling and product count change. For equal total price
keep a minimum count. In increasing price order retain strictly
decreasing counts. Every discarded point has a retained point
weakly better in both coordinates. Every suffix can be appended
to either because there is no cross-load condition. Induction
therefore proves optimality for a price ceiling in this model.

The D saving is eight times the sum of n·(1+[x>0]) for
x+c≤q, 6≤n≤min(c,25). For K use DirectFoldCost at K=5,h<6.
Each new fine cell adds 30(a+1) rear products over both versions
per w and 14 per front region per d. Remove the two empty
products at w=0 per d. The separate sharing model subtracts
DirectRearShare savings on the actual threshold of each choice.
No original ceiling upper for a clipped or factored approximation
is inferred here. The prices are full grouped replays. Adopting
the product counts requires validating the implementation and
charging any approximation separately.

## Results

Run from docs/reduction/scripts, with temporary files outside git.

    python3 -I -B DirectOpenSweep2752.py > "$tmp/open"
    python3 -I -B DirectFineFront2752.py > "$tmp/fine"
    python3 -I -B DirectFineSweep2752.py "$tmp/open" "$tmp/fine"

Output SHA256
`f6de465bf31d84f27a933b603ba3d4ed5e7d079613fcea7cbbaa55053288f28e`.
There are 1029 nondominated totals before sharing and 1493
after. Selected schedules below are identical in both searches.

| Buy μG | Δ s before sharing | Δ s including sharing |
|---:|---:|---:|
| 0.014966 | −160.973532 | −590.652608 |
| 0.755745 | −57.722812 | −509.479048 |
| 1.000898 | −2.464792 | −464.883688 |
| 1.257045 | +52.022888 | −421.671166 |
| 1.404249 | +111.954896 | −376.917150 |

All deltas refer to the original dense baseline. In particular
the 1.000898 buy takes K at load 14 and loads 19 through 26,
D elsewhere. Compared to the current D-only projection it
buys 1.028989 μG at +165.653144 s without sharing. Use
+24096 B before sharing including D and +46096 B with sharing,
high risk. No kernel or memory measurement.
