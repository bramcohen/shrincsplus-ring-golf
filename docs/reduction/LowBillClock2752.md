# Section six CPU substitutions after the first time cuts

Use NonceTimeRank2752 TR1 and NonceTimeCuts2752 at 5a25dd03a.
Retain W22.T4 for the reference regular 56 schedule, W22.T10 for
interior and the zero-time-credit W22.T5. This gives 16997.268082
CPU seconds before the changes below. The old LowBillGates estimate
of 75687 seconds charged the dense Walk before the RP replacement.
None of that difference can be spent again.

| TR1 rank | Family | Reference after T4/T10 | Replacement | Evidence |
|---:|---|---:|---:|---|
| 4 | G6.2 regular 56 | 5278.690000 | 2798.973476 | AreaScalarCheck2752 A56 a7beb5c16 |
| 5 | G6.1 pooled and other direct | 6000 | 4709.552500 | LateMoments2752 GM 256fe6efd |
| 10 | G5 binary | 3024.495150 | 2419.383650 | InteriorSingleTag2752 ST 40b1483ab |
| 14 | G4 D and RP | 2694.082932 | 1927.738418 | WalkPairedTags2752 PT and DR 9b44b7df1 |

Each new cost replaces only its named inner calculation. DR is the
existing DirectRearShare row. Keep the 6.3 comparison reserve of
300 CPU s separately if outside the parent. Retain G5.3 within G5
and do not credit any overlap with the FullLow donor, residual
launches or rerunning a second supplier. The unchanged term plus
the new term replaces the old sum by additivity on disjoint jobs.
If a launch or consumer cannot actually be separated, report its
joint cost instead. The rates combine donor times and stress models.
No guaranteed wall savings follow.

## Sensitivity

Run python3 -I -B docs/reduction/scripts/LowBillClock2752.py.
Output SHA256 1ccb4a74ad6fb6940d4be2bbf545ecd6dae5fe2566b021881a8d2338dabd6559.
Rows vary paired-tag μs, live read μs and geometric share together.
Signed arithmetic is in integer CPU microseconds.

| Parameters | New 56 | Saving vs 56 | New 60 | Saving vs 56 if switched to 60 |
|---|---:|---:|---:|---:|
| 45,3,1/2 | 11855.648044 | 5141.620038 | 12958.755300 | 4038.512782 |
| 60,5,1/4 | 14239.359018 | 2757.909064 | 15911.514898 | 1085.753184 |
| 30,2,3/4 | 10174.278042 | 6822.990040 | 10992.860986 | 6004.407096 |

The 60 schedule has the reproduced scalar bill totals. Its reference
is 8127.552 instead of 5278.69 for the area lanes. Against that
larger reference the central saving is 6887.374782. Use only the
4038.512782 central difference if comparing its time to the smaller
reference, and carry the actual μG of the selected schedule. The
two alternatives below are rollups under their respective parent
prices, never incremental to their constituent rows. Both require
239000 additional proof bytes beyond T5, T10 and the chosen area
parent allowances. The central 56 estimate alone would reduce a
5600 s ideal wall gap by 2570.81 s at full two-worker utilization.
The remaining gap, new proofs, actual queue build, memory, replay
and missing suppliers are unresolved.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.3–5 W17.C56 | 2 | astra-w17 | LowBillClock2752 rollup PT DR ST GM A56 after T4 T10 | 0 | +239000 | −5141.620038 |
| 11.6.3–5 W17.C60 | 2 | astra-w17 | LowBillClock2752 rollup PT DR ST GM A60 vs mixed 60 | 0 | +239000 | −6887.374782 |
