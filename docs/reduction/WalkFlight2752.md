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
