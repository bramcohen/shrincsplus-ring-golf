# Late padding after RS-10b

Assume the regeneration in 91cd900c12892b6633534bf934c7b8ee60e1f3d6
is adopted alongside the RS-08 frames at 696ed294df502255cfa79f193d2b179be496ce18.
The seven S1b pairs from [FixedPhysicalPad2752](FixedPhysicalPad2752.md)
fall from 1068838 to 79211 raw bytes. Keep all 51 S1b width/load
checks here. Credit zero S1b bytes. The earlier schedule remains an
option for reducing check count if regeneration proves expensive.

Keep the original Final and pooled incomplete checks. Use unrestricted
keepAll as in [JointReceiptFrontier2752](JointReceiptFrontier2752.md).
The deep price before Sweep is 388974387 + 9256927 + 21242 + 114961936
ticks, including middle spill once. Keep F = 1136 and the tight
J = 4271/2. Put T = 2^20. The following are alternative schedules.

| Sweep | Late endpoints shared across widths | D | T L | Joint slack in ticks | Gross raw bytes |
|---|---|---:|---:|---:|---:|
| all | 7,11,13,15,17,19,21,23,25,28 | 518498808 | 1626416044 | 9279461 | 1016355 |
| padded | 11,14,16,18,20,22,24,26,28 | 533914550 | 1620208477 | 71286 | 1012955 |

Prefer the first row for size alone. The second reduces Sweep from
78 to 18 width/load checks and Late from 30 to 27. Use loads
47,51,56,62,68,72,73 within range for padded Sweep as in
[JointPhysicalPad2752](JointPhysicalPad2752.md). For both rows,
extend the whole late event to the next endpoint by
[LateWholePad2752](LateWholePad2752.md), then add 384789314 ticks
once for incomplete. Require the endpoint suppliers of
[LateEndpointOnly2752](LateEndpointOnly2752.md).

Both rows need the joint receipt change, including the mean bound
28080 and the pre-rounding duo price. Indeed D ≤ 644188467 and
the slack is 5584610697 − D − T(F + J + L). Use the variable split
in JointReceiptFrontier2752. If retaining the old split, keep
the eleven Late endpoints of FixedPhysicalPad2752, giving T L =
1500900504 ≤ 1440 T and 876585 gross raw bytes. Either Sweep fits
that split since D only decreases from 624509691.

Run the scripts LateEndpointOnly2752.py and FixedPhysicalPad2752.py
in docs/reduction/scripts with python3 -I -B. The first minimizes
retained bytes over shared contiguous intervals. At a fixed last
endpoint every continuation adds the same price and bytes to each
prefix, so discarding dominated prefixes preserves the optimum.
The second checks these schedules directly from the rows and Git
blobs. RS-10b leaves LateDirect unchanged in its own diff. All Late
sizes use the smaller RS-08 inventory. Count only Frames, Charges,
Dates, Ready and State at omitted loads 7 through 28. The totals
exclude projection, Sweep and low-load savings and overlap other
Late proposals. They require removal of all incoming dependencies.
Adapter bytes, kernel time and packed savings remain unmeasured.
