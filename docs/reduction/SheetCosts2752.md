# Paired replay ledger after both changes

Start from 027fe2d842 and overlay the src changes at 32f1ea6836 for
the low side and 1c81248bee for the high side. They change disjoint
source paths. The two lakefile lists must be combined when integrating.
This audit prices the modules and caller edits only. It does not
establish a successful Lean build or a time bound.

| Low | High | Low only | High including shared | Caller edits | Raw total | Transferred |
|---|---|---:|---:|---:|---:|---:|
| Original | Original | 1,569,717 | 331,112 | 0 | 1,900,829 | 1,310,994 |
| Sheets | Original | 238,701 | 331,112 | −906 | 568,907 | 392,373 |
| Original | Sheets | 1,569,717 | 121,037 | 0 | 1,690,754 | 1,166,106 |
| Sheets | Sheets | 238,701 | 121,037 | −906 | 358,832 | 247,485 |

On the low route 38 incoming edges have changed across six callers,
covering the same 22 loads. Of the 238,701 B, 147,994 B are new
and 90,707 B are retained support. No WidthRun or PairedLowProfile
is reached inside this cut. Four dependencies costing 24,234 B are
shared with the high route. Charge them once, in the high column.
A standalone price for the new low route must include those four
modules if not already purchased elsewhere. The two high entrances
still require the schedule. Its new closure inside the cut has 66
modules, with no old PairedHighBundle. Both changes together reduce
the raw debit by 1,541,997 B.

The earlier conditional ledger started from 35,110,484 B before
restoring either supplier. With the same transfer ratio
(341/467)(4411/4670) the new debit gives **35,357,969 B**, exceeding
32 MiB by **1,803,537 B**. This improves the fully restored forecast
by 1,063,509 B. The gap remains positive. Do not charge a second
reduction for the width split, the mask encoding or the high packing.
This overlay makes no changes to the separate cache or image forecasts.

## Replay

Run `python3 -I -B docs/reduction/scripts/SheetCosts2752.py` with
the three objects above. The exterior set is the union of the original
low and high outgoing boundaries from PairedRestore2752. For each
changed caller take the old and new differences of its import sets.
Traverse those entrances and the high schedule separately until that
boundary. Each visited module has a path from an entrance, and closure
under internal successors gives the reverse inclusion by induction on
path length. The two original closures reproduce both the earlier
module counts and byte totals. The script asserts that all changed
internal files occur in the respective closures, subtracts caller
savings once and applies the ratio only after taking the union.
