# Section six against the two gate scenarios

Pin GateVerdict and AreaMix at c6f3361eb on main. Both scenarios
use NonceTimeGate at 60eb660de with the 1043.53 s regular area
correction. NonceRestGate at ce555759e explicitly carries over the
fixed G4–6 terms. Use the corrected 56 reference once. In particular
the 852.97 s W22.T10 option is absent from that reference and the
804.84 s regular T4 change is irrelevant when replacing all area
lanes. Keep G2, G8 and the direct fee increments unchanged.

| CPU s | Gate reference | Core | Extended |
|---|---:|---:|---:|
| G4 | 2694.082932 | 1927.738418 | 1813.164748 |
| G5 | 3877.465150 | 2419.383650 | 2305.679540 |
| G6 direct | 6000 | 4709.552500 | 4571.463000 |
| G6 area | 6083.530000 | 3902.080732 | 3176.916490 |
| Total | 18655.078082 | 12958.755300 | 11867.223778 |

Core uses [LowBillClock](LowBillClock2752.md) C60 plus W22.T10
and W22.T5. Extended additionally uses SG after PT, TR after ST,
BG and PF after GM, and LR after A60. All four increments affect
different loops. No PC, K3, SS, CS, stride, AM, extra split or
additional Load credit. Keep the 239000 B core reserve plus 20000
for T5 and T10. Conservatively retain the mixed alignment and
variable-width reserves of 24000 and 12000 even though the scalar
supplier may replace their code. Extended adds 198000 B.

Both options **replace** the D16 forecast by the 60-lane mixed
forecast. The bookkeeping difference 33−27.15=5.85 μG applies
only if those two allowances are comparable in the same account.
Require a new price fit before using either. Relative to mixed
60 at 8127.552 s with its proof reserves already paid, the options
instead cost zero extra μG, add 259000 or 457000 B and save
7740.344782 or 8831.876304 CPU s. These are alternative baselines.

## What can still fit

Run python3 -I -B docs/reduction/scripts/LowBillGateBridge2752.py.
SHA256 e201ea33324a8cde63664b10bd33fb3459b8d2bd17f758dea6ccf8016e688321.
Use the displayed approximate inputs to show the arithmetic,
without inferring microsecond measurement precision.

In the partial history model after the percentage redesign and
extra ceilings, work is 114442.56−46574.514+1198 before these
cuts. Keep the full 7144.63 CPU s idle penalty as a stress case.
If unmodeled work plus additional idle time is H and the realized
section-six saving is S, the two-slot necessary condition is

    H ≤ S − 4210.676.

This follows by adding work and idle time and comparing to 72000.
With no omissions the saving must reach about 74% of core or
62.1% of extended. At the full modeled savings only 1485.647
or 2577.178 CPU s remain respectively. Exclusive durations need
remeasurement. Feasibility of a schedule does not follow.

In the larger coverage model with ReaderWidth use the separate
5854.0547575 s allowance. Subtract S from each Product deficit
once. The optimistic, central and high deficits remain respectively
17528.67, 20962.03 and 25738.48 CPU s for core, or 16437.14,
19870.50 and 24646.95 for extended. Add 7373r and other omissions.
No percentage Product credit in this model. Both plans still
increase the source deficit. None of the timing gates is certified.

| Parent and key | Stage | Owner | Evidence | ΔμG forecast | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.3–5 W17.GC | 2 | astra-w17 | LowBillGateBridge2752 core rollup vs corrected 56 | +5.85 | +295000 | −5696.322782 |
| 11.6.3–5 W17.GX | 2 | astra-w17 | LowBillGateBridge2752 extended rollup vs corrected 56 | +5.85 | +493000 | −6787.854304 |
