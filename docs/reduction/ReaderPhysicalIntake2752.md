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

## Provenance of the five differing paths

For each path, the W21 blob equals the blob in the parent of the
identified W19 commit. The W19 snapshot blob equals the blob in
that commit. Both equalities were checked byte for byte with
git show. The 422-byte difference is between these duplicate
paths across snapshots and does not describe final package size.

| Path | W19 commit | Extra bytes | Changed text |
|---|---|---:|---|
| ReaderMenuStart2752 | 76cdb6fa4 | 4 | OwnerView.rowsStart destructures two additional TipRead fields. |
| ReaderOwnerCache2752 | f960b5ae2 | 104 | HalfBorn records both child nonce equations. History.weaken carries them. |
| ReaderOwnerHalf2752 | f960b5ae2 | 238 | fillBothBorn passes both nonce equations to completeBorn. |
| ReaderOwnerHalfChain2752 | f960b5ae2 | 72 | completeBorn takes the two equations and saves them in HalfBorn. |
| ReaderOwnerHalfRead2752 | f960b5ae2 | 4 | History.halfRead skips the two extra fields during destructuring. |

The TipRead change is in SignLogRetainedOwnerTip2752, outside
the inventory prefixes. It adds the tip capacity bound and
Stores.Menu.High. OwnerView.tipSite returns TipRead and has the
same source text at the two pins. The source of that bridge
alone therefore cannot distinguish the dependency versions.

The extra HalfBorn fields are used in the W19-only
ReaderPhysicalChildren2752 file added at f960b5ae2.
History.squareChildren extracts both equations and combines
each with commonNonce and the square table's correctness
equation. Its result gives the ordered child indices used by
the live rank route. These are source dependencies and
statement changes, with no new build evidence.
