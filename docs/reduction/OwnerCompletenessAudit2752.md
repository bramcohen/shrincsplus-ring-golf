# Owner completeness across the three inventories

**SignLogOwnerComplete2752 is an explicit planned root.** Its original
allocation is 298 B. The planned dependencies include 14 of the 17
owner dependencies in the [unimported subset](OwnerInventory2752.md).
The projected charge for those 14 is **79,668 B** including the
two-byte RowBoot import increase. The other 3,445 B of the 83,113 B
unimported subtotal is for the independent LocalWitness and LowerSupply
roots. All numbers here use the 18-root outside list at d92a4a6c3.

At 7861ba0a8b the owner theorem applies installedCompleteOfOwnerRows
to InstalledRows.physicalOwners. This older closure does not coincide
with the current projection. The following abbreviates SignLog…2752.
The first row contains the nine identical providers with explicit uses.

| Providers reached from the old owner root | Original plan B | Charged B |
|---|---:|---:|
| CanonCalls, FailureCounts, HeapSchedule, MatchedReturns, OwnerSaltFixed, OwnerSavedPair, OwnerScanTables, PacketClass, TargetTape | 45,953 | 45,953 |
| HeapRuleChildMiss and HeapRuleChildRun, changed providers | 28,084 | 28,084 |
| CapRowBoot, changed result | 2,831 | 2,833 |
| CapRefusalPrefix and OwnerLocal | 2,798 | 2,798 |
| OwnerTableStep, RingPaidSearch, HeapRootMatchCost | 4,961 | 0 |

The last three have planned replacements at 5ea7ad0ca. A5HeadRoom
drops OwnerTableStep. A5History and A5Search drop RingPaidSearch.
HeapTraverse drops HeapRootMatchCost. RingPaidSearch is itself
byte-identical across versions. Thus there are ten identical blobs,
nine with the reported explicit source uses. Check the revised clients
at integration. In particular keep the integration result needed
by UpperReady when reconciling RowBoot.

## Whole-root check

The old checkout reaches 11,540 local source modules. Of those, 8,114
occur under the same root in the projected graph and 301 occur only
under other planned roots. The projected owner itself reaches 8,263
allocated names. These counts use the graph after WalkMeasured2752.
They describe names, before charging raw replacements and allowances.

The other 3,125 old modules include 634 with earlier allocations and
2,491 outside the original name inventory. These include vendored
sources and superseded proof routes. Neither the original byte totals
nor their differences are incremental savings. Of all SignLog names
in the old closure only 26 are outside the projected plan. Of those,
25 had earlier allocations and one requires explicit reconciliation.
**SignLogRetainedResume2752** supplies ArchiveAt in A5History, line 104
at 5ea7ad0ca. This 966-byte provider is present on both owner branches
and absent from the frozen inventory. Preserve it and reserve its cost
unless already covered by a separate allowance. No inference about
the completeness of the other families follows from this check.

For a reproducible comparison run
`python3 -I -B docs/reduction/scripts/OwnerCompletenessAudit2752.py DIR ROLES`
with the OwnerInventory2752 inputs and 7861ba0a8b. The 3,244 lines
have SHA256
`911727e316a11923f6b6448ee028ccdecbe339498d51635771c8cc432c9da446`.
Lines 10–26 give name, main and integration bytes, identical-blob bit,
original allocation, projected owner membership and import adjustment.
The remaining lines identify old names outside the planned set and
direct edges into previously unallocated names. Traversal uses the
same header reader for each tree. Expand each present local module
once. A discovered name has a path by construction, and induction on
a local path adds each subsequent name when its predecessor expands.
Absent source blobs have no inferred dependencies. This is a source
inventory only. It does not prove a linked completeness theorem.
