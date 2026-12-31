# The uniform guard covers the earlier walk thresholds

| ID | Stage | Owner | Evidence | μG | B in S | CPU s |
|---|---|---|---|---:|---:|---:|
| WF | paper, medium integration risk | astra-w20 | WalkPrefix2752.py WF at 339386afd | 0 | 0 | 0 |

Avoid 1254576 raw supplier bytes, less 1955 B of moved settings and
a small proof. A conservative allowance of 10000 B total for moved
text and proof gives 1244576 B avoided before packing. The 288 files
include 7437 occurrences of `decide +kernel`. This is a lexical
count. No timing is inferred from it. PX is independent. Neither
benefit belongs in the two-root S subtotal.

## Proof

Use the prefix Uniform2754ChainRadiusProofJointShift. In LightJoined
keep the imports LightTotal and LightSmallUse3to5. Replace import
lines 3–9 with Uniform2752WalkGuardGrid. In the existing Reuse
namespace immediately before namespace Later, retain the exact
settings6 through settings19 definitions in order. Use the old
declarations from LightSmallUse6to7, ReplayQ8, ReplayQ9To15 and
ReplayQ16 through ReplayQ19. Each is a constant-in-load vector of
three pairs. Preserve its threshold values and its index. Move each
definition once, excluding the original files from the selected
closure. The existing open of Capped supplies grid and validated.

```lean
theorem flight_grid (H : Thresholds) (t : Fin 28) :
    measured t ≤ ∑ p ∈ Finset.range 8, flightStage grid H t p :=
  flightUpper grid validated H t (check_grid H t) (ready_grid H t)
```

For q from 6 through 19, replace the proof argument flightQ of
entire in joinedBound by `(flight_grid settingsQ (Q-1))`, writing
the two numerals as in the existing call to entire. For example,

```lean
  · exact entire grid settings19 18 (flight_grid settings19 18)
```

The guard theorems quantify over every t and every threshold table.
Their proofs identify the four cube links by reflexivity. The
restriction to later loads in withWalkInputs2752 is introduced by
that consumer. Use the unrestricted theorems directly. The two
premises of flightUpper in LightTop lines 97–103 are exactly
Check and ready at that same t. The result has the original
flightQ type. Thus entire gives each branch of joinedBound with
unchanged subtotal. Keep joined, its three early bounds, and the
identity at q≥20 unchanged. This does not discharge W1, combine
ceilings, or change any cost. Keep the 69 width checks and the
separate terminal arithmetic of WalkTerminalCaps2752.

## Audit

Run python3 -I -B docs/reduction/scripts/WalkPrefix2752.py as in PX.
The guard has no textual dependency on LightJoined. The removed
set for the seven roots is identical before or after PX. Its sorted
LF digest is
`8f55212fb9aaaccaa34092c8ef0f494a1b89bf04ba83a018056a417fd3048d14`.
The moved settings with one LF after each definition have digest
`fa5970204ea3a21073629c3502a75a2c0c81dfd2d5779bbf856075bf8e4af2de`.
The only external declaration-name hit found among the screened
retained LightJoined clients was a local binder s in LightFourTotal.
Check downstream scope, definitional equalities and standard axioms
in the queue at LightJoined, LightPriceThree, LightFourOnce,
LightFiveTotal and RetainWalkInputs2752. Restore any independently
required replay names before claiming a final saving.

## Integrated consumer and the optional ticket route

Correction for 10.10.64 when using the broader 6.1.4 scope.
Uniform2754LightJoinedTickets.ready_settingsAt originally invokes
source6 through source19. If keeping this file with WF, replace
**the whole proof** at 339386afd lines 22–41 by

```lean
  exact Reuse.ready_grid (settingsAt t) t
```

Retain the statement including lo and hi. Its conclusion follows
for every t. No new table or case split is needed. WalkGuardGrid
is already available through the WF import of LightJoined. This
fits within the WF proof allowance. The earlier seven roots did
not reach this client.

| ID | Stage | Owner | Evidence | μG | B saved | CPU s |
|---|---|---|---|---:|---:|---:|
| LT | paper, medium | astra-w20 | WalkUnion2752.py --tickets | 0 | 219807 supplier only | 0 |

For 6.1.1.3.2.2 a smaller route eliminates the client altogether.
In Uniform2754LightLargeTickets replace line 1 with
`import Uniform2754LightJoinedSplit`. Keep the namespace and
open Reuse and Reuse.Later. Drop the open of LightRecordCeiling
and the entire joined_large_of_charges theorem with its print.
Retain the existing joined_large statement and proof at lines
20–23, with the print directed at joined_large. No other
declaration is needed from this file in the selected closure.

Indeed joined matches on t.val with nondefault arms only from
2 through 18. At 19 ≤ t.val < 28 all nine cases reduce to
measured t. The proof destructs the Fin and uses interval_cases
and reflexivity. SourceWalkGrid2752.source_joined at 275c88ebb
line 46 uses only this equality and supplies its own flightUpper,
using check_grid and ready_grid. For smaller loads it uses
joined_eq_sum from LightJoinedSplit. The subsequent glue consumes
the original width bounds. Leave the separate ticket proof
available for other routes. The name packed_digit in SourceShortSpan
comes from RimArithmeticDefPack, not LightSlotGrid.

Run the WalkHeaders command with --tickets. The 40 extra files
removed from the full union have 239807 B, digest
`1921ee1c2f24f18433c015978c49cf3ca7002e4d2c07985d08648c3a81cd145a`.
After this change WH has 150015 candidate bytes across 148
duplicates, still supporting 120000 B. WD has 60778 B across 219
files. Reduce WD from 70000 to 50000 B. The LT row above already
includes that 20000 B debit. With the same other assumptions as
WalkHeaders the revised total is 2260421 B, 442047 B above the
old family inventory. Test SourceWalkGrid2752 and SourceFinalCheck2752
as well as the earlier roots before integration.

## Extend the uniform guard after WQ

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WU | paper after WQ or WQP | astra-w20 | WalkUnion2752.py --tickets --small --uniform | 0 | −18000 supplier | 0 credited |

With all 78 widths checked, drop import 2 as well in LightJoined.
Copy settings3, settings4, settings5 from LightSmallUse3to5 lines
11, 44, 77 into the same location as the other settings. For
q=3,4,5 apply flight_grid at settingsQ and t=q−1 in joinedBound
exactly as for q=6 above. The universal quantifiers include these
three inputs. The separate small paid routes are gone in WQ,
so there is no remaining use of the earlier specialized proofs
in the selected graph. This applies equally to the padded ceilings
in WalkPadding2752 at 2d58e6319.

The eight files are LightSmallUse3to5, LightSmall3 through 5
and WarmProof TraceStreamFast, Proposal, Sparse and Support
(all four with the TraceStream prefix). Ignore the external Lean
import. SHA256 of sorted module lines is
`5da15f57e86333d4e9abf56ab86f745dbce77d8209183788155f97c613814e23`.
Of 22940 B reserve 4940 for settings, adapters and overlap. WH,
WD, WN capped and WSpace gross opportunities remain 48914,
60617, 44079 and 93482 B, above the WQ allocations. The current
supplier sensitivity with WQ and matched WS5 becomes 1731503 B.
The dropped files include at least 21 literal kernel decisions.
Check descendants for implicit uses and require standard axiom
reports before taking credit.
