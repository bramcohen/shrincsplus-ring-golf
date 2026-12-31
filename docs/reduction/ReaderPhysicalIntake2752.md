# Physical reader source inventory across branch snapshots

The 53-path inventory is the src/ReaderPhysical*, src/ReaderOwner*
and src/ReaderMenu* set ending in 2752.lean at d6e732d357.
This check reads committed trees and textual import directives.

| Snapshot | Inventory paths present | Import edges into the inventory from other src modules |
|---|---:|---:|
| W19 2ed305df1 | 53 | 14 |
| Main 339386afd | 0 | 0 |
| W21 f6057d324 | 27 | 4 |
| W22 8acdf6a0b | 0 | 0 |
| W23 9dd2c0f59 | 0 | 0 |

Source paths were compared with git ls-tree -rl. The 27 W21
paths all appear in the W19 inventory. Of these, 22 have the exact
same Git blob ID, covering 78,029 source bytes. Five shared paths
have different blob IDs.

- ReaderMenuStart2752.lean
- ReaderOwnerCache2752.lean
- ReaderOwnerHalf2752.lean
- ReaderOwnerHalfChain2752.lean
- ReaderOwnerHalfRead2752.lean

The four W21 edges are SignLogA5LiveTip2752 to ReaderOwnerAppend2752,
SignLogRetainedAtHit2752 to ReaderMenuStart2752,
SignLogRetainedOwner2752 to ReaderOwnerRootAt2752, and
Uniform2752NonceSupplier to ReaderPhysicalLocal2752. The W19 snapshot
has these four plus ten other direct edges. All are textual counts.

This identifies shared paths to reconcile at integration. No
package manifest, final roots, declaration closure or Lean build
was available in this check. Keep 2.7.2 at stage 2 and book no
source saving from the shared blobs.
