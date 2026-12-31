# Front and selection reconciliation

[FoldPlan](FoldPlan2752.md) allocates 1,134,493 B against
6,845,476 B in the pinned plan (5,284,293 Front and 1,561,183
selection). Here is a disjoint scenario. No integrated savings
are credited. The table combines planning prices and raw new
source sizes, so a reachable-closure measurement is still required.

| Change | Running B |
|---|---:|
| Start | 6,845,476 |
| Substitute the 8,668 B materialized selection witnesses of W20 for eleven tables priced at 1,546,839 B | 5,307,305 |
| Regenerate ColData, ColGroups, SetsData, ShortData and Pieces in place of 2,952,624 B | 2,354,681 |
| Regroup Menus, MenusAll, MenusCheck and Agg in place of 330,515 B | 2,024,166 |
| Drop MainR and ExtraR witnesses priced at 1,134,331 B | 889,835 |
| Add 26,108 raw B in ten Front modules and 4,113 raw B for selection indexing | 920,056 |
| Add 43,780 hex digits for 796 masked cuts before declarations | 963,836 |
| Left for integration, verification and metadata within target | 170,657 |

Use the Front inventory and selection family from ResidualMix2752,
grouping module suffixes before the first digit. The selection
substitution is W23.ST, counted once. The index proof is budgeted
additionally until replacing the original table dispatcher is verified.
Do not stack the older payload or packed-block savings on top.

## What works and what remains

* [Reach](FrontReach2752.md) reproduces 42,806 paths and 352,211
  nonexceptional deletion records. The relaxed bound needs an efficient
  table implementation. [Routing](FrontWork2752.md) groups complete
  keys. Integrate the path stream, literal-free price evaluator and
  collision-safe routing into one closed check.
* [Menu](FrontMenu2752.md) verifies all 4,284 prices at 612 inputs.
  Independent replay ReaderFrontPackedCross2752 at
  62e02bb5d1e511cbfb4c231117c2773434c4f41d also reports agreement
  for all fields.
  [Total](FrontTotal2752.md) verifies 3,360 post-rounding fields.
  [Split](FrontSplit2752.md) verifies the minimum shared cuts against
  the old prices. Supply the 20 concrete guard and split proofs on
  regenerated inputs and the dated dispatch to front_le. A new
  certificate must recheck every discarded menu item.
* [Selection](FrontSelect2752.md) passes all 10,134 row comparisons.
  [Index](FrontIndex2752.md) derives the dictionary from the polynomial.
  Measure its use in the actual nine endpoint checks before replacing
  the original dispatcher. Neither independent numerical replay nor
  a pending queue job establishes the Lean theorems.

Front root Uniform2752FrontSplit at 0572f3b2e includes the three
new W17 modules and all W23 routing roots. Selection root
Uniform2752FrontSelect at 41b772b96 includes the W20 dependency.
The numerical delta for the replayed prices is 0 μG.
