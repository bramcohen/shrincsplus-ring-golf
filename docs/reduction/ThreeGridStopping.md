# Stopping rules on the pooled calculation

**Historical calculation.** The marker factors shared through `three_grid_upper.lanes` use 1/1024 for grade zero. [The actual grade-zero charge](ThreeGridPooled.md) is 1/512. The old script is retained to reproduce these tables. Do not use their totals as upper certificates. The [slot pilot](ThreeGridSlots.md) uses the corrected factor.

The opening and prefix estimate are fixed to [Pooled Prices](ThreeGridPooledPrices.md). Use the complete terminal table from [Exact](ThreeGridExact.md). Run `python3 -I -B docs/reduction/scripts/three_grid_stopping.py` for all rows or append the desired row numbers. This is an exact rational comparison of a finite set of policies with the same prefix rounding as before. No optimality over other policies is claimed.

Each line gives row, candidate scale, booking, empty-mask subtotal, candidate price, running best price, running best positive increase, then the number of shape choices currently using each scale in order. All costs are ticks of 2⁻³² μG. Each price sums the ceilings of the 72 cell prices. Positive increase compares to the booking separately at each cell before adding. The table below uses the last line per row. The empty-mask column keeps the whole endTable and removes nonempty masks only at rolling dates. It is a floor for this particular prefix calculation. It can exceed the cost of a tighter prefix estimate.

## Candidate family

Scale zero denotes continuing through the full bands. For u in {1/8,1/4,1/2,1,2} use the same H, wave and g=H+1 with a fixed rule at each slot. The following scalar costs select a decision. They never replace a price in the final sum.

For a mark of grade k, weight the idle tariff by u times 11/1000 for early or 17/1000 for late. Add the reuse tariff times 3u. Call this number y(k), including grade zero for a direct record. The score of m names taken together in the same band is y(k)^m/m! by the binomial expansion over the two split groups.

At band j with remaining quota G, let L be the number of available names. Given the slot's initial assigned count n and remaining horizon r, the policy knows L=H−n−(H+1−r). The horizon cannot run out on a legal route. Zero quota costs one. An infeasible route has score zero and no records. With no names and positive quota choose continue, which ultimately has no records.

1. For continuation sum over m as in Exact, multiplying the group score by the best score at the next band, quota reduced by m times capacity and L reduced by m.
2. At the same state compare packet lengths zero through three. Length zero or quota zero scores one. Otherwise sum over grades k from j through cut−1, multiplying y(k) by min(1,capacity(k)/G) and the recursive packet score with one fewer name, one fewer ticket and the reduced quota. Subsequent grades have the same lower limit j. With no names a required nonempty packet scores zero.
3. Prefer continuation on ties, then shorter packets. At the first band the zero finish suppresses the direct alternative. Compare it separately to the best other choice plus y(0), choosing zero only on strict improvement.

Use none for continuation and some l for a finish of length l. This depends only on [policy arguments](../../src/Uniform2754ChainRepairPhysicalAdaptive.lean), and can ignore suffix demand. Inaccessible inputs can use some 0.

## Actual supply and selection

Repeat the strip enumeration in Exact with the chosen stopping rule. At a finish, [bag](../../src/Uniform2754ChainRepairPhysicalSchema.lean) describes exactly the packet grade sequences enumerated in step 2. Each ticket introduces a singleton group, with its actual idle and reuse tariff and the fraction in [ticketCost](../../src/Uniform2754ChainRepairPhysicalPacked.lean). Grades appear in order in the sketch, including repeated grades. No factorial for an entire packet is appropriate. Retain the split-group factorials on the ordered prefix as before. The ribbon, mask, ordered group counts, ticket grades and return splits still determine the anonymous strip and its mass, so the same BinBound argument applies. Roll this supply using the original rational prices. The script checks the empty-mask comparison for every prefix sum.

For each row, date, width and shape choose the least of the six **whole** estimates, keeping the first on ties. This selects one Menu before summing over atoms or target heads. The [Menus](../../src/Uniform2754ChainThreeProfilePrice.lean) index permits exactly this dependence. No individual continuation entry is minimized across policies.

## Prices in μG

| Row | Booking | Empty | Full bands | Selected | Positive increase |
|---:|---:|---:|---:|---:|---:|
| 0 | 7.13884365e-05 | 0.00178525108 | 0.00308241416 | 0.00308241416 | 0.00302897627 |
| 1 | 0.000864667352 | 0.0686365883 | 0.127627132 | 0.127627132 | 0.126764833 |
| 2 | 0.00979162659 | 1.01026539 | 1.99064395 | 1.99064395 | 1.98085233 |
| 3 | 0.0687066212 | 8.56198226 | 17.7361551 | 17.7343847 | 17.6656781 |
| 4 | 0.337043158 | 49.4114283 | 107.162035 | 107.149628 | 106.812585 |
| 5 | 1.2568995 | 212.329505 | 481.62373 | 480.9019 | 479.645 |
| 6 | 3.78057924 | 720.237476 | 1708.67265 | 1707.13794 | 1703.35736 |
| 7 | 9.39229864 | 2003.80973 | 5040.99371 | 4987.87898 | 4978.48668 |
| 8 | 19.9841029 | 4703.27934 | 12635.4913 | 12292.6205 | 12272.6364 |
| 9 | 36.9841631 | 9525.73373 | 27594.1664 | 26210.0933 | 26173.1092 |
| 10 | 60.9831387 | 16925.7173 | 53510.9377 | 49445.5492 | 49384.566 |

Only full enumeration and scales 1/4 and 1/2 win any ties or strict comparisons. In row 10 the selected price uses full enumeration six times and scale 1/2 for the other 210 shape choices. Even the empty-mask contribution to this upper estimate exceeds the booking in every row. Improving the stopping rule alone cannot make this calculation certify the bookings. None of the columns supplies a necessary rebooking amount.
