# Two-way trades against the post-bundle gap

**No priced combination here closes 10,746,608 B.** There is no
finite cumulative μG quote for reaching the gate with this menu.
Even a fictitious single pool would not make the modeled bytes
available. The indicated design decision is whether to replace
a large proof family or build a shared producer across families.
Keep the current security caps for this review.

## Direction and compatibility

Use positive savings for freed resources. Prices are μG unless
marked as ticks. The heavy cap, low balance and three ordinary
columns have separate consumers. Never transfer a saving between
these accounts without a new composition proof.

| Direction | Supplier alternative | Price | Saved B | Saved s | B per μG spent |
|---|---|---:|---:|---:|---:|
| spend | G2.1 omit endpoint 20 | 3 ticks | 268230 | 1170 | 93753180160 |
| spend | G2.1 omit endpoint 13 instead | 36688 ticks | 265119 | 1170 | 7577339 |
| spend | G5 strict binary profile | 47 | 15000 | 42.53 | 319 |
| spend | G6 D16 coarse incomplete bound | 27.15 | 0 | 0–5040 | 0 |
| spend | G2 raise four cuts | 0.708087 | 0 | 48 | 0 |
| spend | G2 omit split from tight baseline | 1.476013 | 0 | 60 | 0 |
| spend | G2 H287 vs 624 | 50810 ticks | −4096 | 703 | −84530 |
| buy | G2 B4one vs 624 | 141788 ticks | −1024 | −3 | — |
| buy | G2 B4eight vs 624 | 270817 ticks | −1024 | −17 | — |
| buy | G2 B4610 vs 624 | 368436 ticks | −2048 | −76 | — |
| buy | G2 restore split vs unsplit | 1547711 ticks | 0 | −60 | — |

The first ratio uses the exact tick price, unlike TradeRanks' conservative
three millionths. The split and its inverse cancel. Use one B option,
one sweep and one endpoint deletion. See HeavyBuy for compatibility.
The improved pair of H287 and B4eight with deletion 20 saves 263110 B
and 1856 s while recovering at least 219996 ticks vs tight 624.
If minimizing source alone retain 624 and remove 20. With G5 the
two positive byte cuts total 283230 B at 3 heavy ticks plus 47 low μG.
Neither expense buys any of the missing S bytes. The G6 nine-bit
trial now supersedes the older +9 estimate in SizeTrades, saving
162088 B after prediction at zero μG only on the shared-bank route.

## Replacing Product by the two-literal bound

For an S trade with a looser constant use ScalarCell at the literal
mean m and fee f with diagonal min(m/2,f), in place of the three
Product thresholds. This removes a page obligation without inventing
a new security result. Rebuild chosenB, the row proofs and all three
sums. For the inverse use Product with actual common-lane readout.
A smaller diagonal than the fixed d=2 choice requires the lane proof
from Columns §3.1. Prices below are changes in weighted totals,
rounded for display. Sort by bytes per diagonal μG decreasing.
The script gives the entire 40-row ranking including seven buys.
For buys the ratio is bytes paid per diagonal μG gained, so prefer
smaller ratios subject to the other columns.

| Direction | Load,width | Mean | Fee | Diagonal | Saved B | B/diag |
|---|---|---:|---:|---:|---:|---:|
| spend | 27,16 | 58.998 | 50.721 | 34.136 | 114071 | 3342 |
| spend | 25,32 | 51.582 | 40.579 | 34.798 | 111237 | 3197 |
| spend | 12,32 | 42.625 | 28.738 | 33.509 | 82198 | 2453 |
| spend | 24,32 | 75.589 | 58.753 | 52.923 | 109645 | 2072 |
| spend | 26,16 | 96.054 | 80.697 | 58.032 | 112524 | 1939 |
| spend | 9,16 | 42.629 | 30.803 | 37.045 | 71470 | 1929 |
| buy | 6,16 | 0.910 | 0.639 | 0.773 | −137902 | 178462 |
| buy | 9,32 | 3.936 | 2.627 | 3.031 | −71510 | 23597 |
| buy | 7,16 | 4.220 | 2.976 | 3.660 | −40416 | 11042 |
| buy | 10,32 | 10.123 | 6.784 | 7.887 | −74010 | 9383 |
| buy | 26,32 | 33.534 | 26.704 | 21.862 | −112845 | 5162 |
| buy | 11,32 | 22.257 | 14.923 | 17.487 | −79997 | 4575 |
| buy | 8,16 | 14.957 | 10.725 | 13.288 | −52456 | 3948 |

The 40 cell-specific and ProductScalar cut families occupy 11250964 B
gross in S. Use one third of each gross size as an explicit sensitivity
scenario after S1–3, S7, imports and dispatch changes. Recompute the
materialized difference before assigning credit. No time credited.
The seven buy rows are currently priced as literals but still have
source present in the 40-cell dispatch. First specialize rootCostV_chosen
directly to the 33 cases, splitting dispatchers and eliminating unused
proofs only when no other consumer remains. This is a **free** modeled
569136 B against S (1707414 B gross). Buys in the table restore source
against this reduced baseline. If retaining all 40, never also claim
the free reduction.

## Combination search

1. Fixed targets and 51 literals leave mean 1545.503274, fee 0.808046
   after reserve and diagonal 11.996996. Each spend alone exceeds
   both fee and diagonal. No one-for-one swap fits all three.
2. Enumerate all 128 subsets of the seven buys. Bound the diagonal
   expense by its room plus the sum of all possible buys. As all
   expenses are positive, for each cardinality stop once its cheapest
   diagonal subset exceeds this limit. Only 15 spend subsets including
   empty remain. Of 1920 pairs 387 fit all columns with exact rational
   comparisons. The largest net byte gain beyond free pruning is zero.
   The least expensive feasible deletion by bytes replaces (12,32)
   with a literal and buys (7,16) and (26,32), adding 71063 B net.
3. Even allowing every retained Product its best common lane for free
   buys only 8.154056 more diagonal μG on the chosen 33. From the
   all-literal diagonal subtract the 32 largest individual savings
   over all 40. This optimal 32-cell relaxation still costs
   7059.979441941… against 7046.28. Hence at most seven families can
   disappear. Even giving away the seven largest gross cell families
   in full saves at most 2427128 B in this family model.
4. With free pruning the modeled gap is 10177472 B. Even ignoring
   every cap and dropping all remaining 33 would spend 12466.941
   mean, 9314.440 fee and 10881.944 diagonal μG for 3181173 B,
   leaving 6996299 B. This deliberately excludes unpriced removal
   of shared dependencies. Such a redesign needs its own proof and
   closure. The shortfall is specific to the priced options.

## Replay

Run python3 -I -B docs/reduction/scripts/Uniform2754WorkerThreeColumns.py
with --rows into a temporary report. Then run python3 -I -B
docs/reduction/scripts/ProductTrades2752.py with the S sizes.tsv
and that report as positional arguments. Output SHA256 with LF
99d2c4786eabd5ea6dd983dd33a5c6e7fcc9c4508bec7940e0882121f9cd7fba.
The replay checked 460999 states and 4427765 terms and both published
digests. It verifies rational changes to prices, not the physical
left sides, integration or the resource gate.

## Audit of TradeRanks at b53e92337

The H and S sections agree with HeavyTrades and SizeTrades, including
the six upward-rounded sweep increments, alternative H13 and the
single 4096 B interpreter charge. S sums to 8203072 B after the
538254 B window change. A strict comparison would need one more
byte than the gap. The stated at-most 32 MiB gate permits equality.
Do not combine the historical nine μG allowance with the new
nine-bit result.
