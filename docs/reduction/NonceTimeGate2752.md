# Ten-hour decision after compatible trades

**No.** The optimistic priced subset costs 113399.03 worker seconds.
On two perfectly busy cores it needs 56699.51 seconds, **20699.51 s
over** ten hours. This is a conditional planning deficit of 5 h 45 m,
before missing work. No clean measurement of the final elapsed gap
exists. Even setting every other family to zero, Product alone is
5916.005 wall seconds over on its historical CPU figures. The decisive
next experiment is a different Product checker.

## Accounting basis

ResourceLedger and TradeRanks at e4d24fb1c. Use 36000 wall seconds
on two CPUs, so at most 72000 CPU seconds. This is more generous
than the 30600 serial target. Compare measured user plus system with
one occupied core per modeled worker interval. Do not add the
difference between process elapsed and CPU. For C intersected by
module name with S, the 664 matches sum to 125677.80 real, 88191.20
user and 6245.24 system. Names need not imply identical source.
The following model carries only successful Product timings from C.
The other scenarios below price disjoint obligations at their own
baselines. This mixes measurements and models, and is no lower bound
on a future implementation.

| Scope | Chosen partial scenario | Worker s |
|---|---|---:|
| G1 | C successful Product after S11 | 83832.010 |
| G2 | HeavySchedule slow proxy less 2137 | 11623.000 |
| G4 | D and RP, including remaining fees | 2694.083 |
| G5 | binary instead of dropping splits | 3877.465 |
| G6.1 | isolated direct alternative | 6000.000 |
| G6.2 | full optimistic D16 effect | 5040.000 |
| G8.3 | 81-file D sample after one batch, narrow and closed form | 332.467 |

The residual G1 allowance is at most 42432.98 s. From current G1
save **41399.03 CPU s plus every omitted second**. Uncharged work
includes the replacement for failed ScalarCellsC, untimed dependencies,
all remaining reader, signer, image and shared work and any uncovered
export and kernel replay. I give those jobs zero residual even after
the 429.80, 319.49, 66 and 39 s supplier proposals. Subtracting them
from zero would be spurious. For scale, restoring historical H3,
H7 and the non-Verifier portion of H8 alone takes the total to
116368.66 before any corresponding changes. H4 and H5 have no
additional charge against their replacement scenarios. Never add
the ledger's dense Walk proxy to the replacement.

## Choice checks

* ProductTrades at 274ff40cd. Of the 651 Product modules in C,
  discard the failed ScalarCellsC entirely and prune the seven
  literal families, including no C charge for (6,16). Retain all
  shared banks and dispatch. This leaves 589 modules, 78297.36 user
  and 5534.65 system. The 33 cell prefixes alone take 74901.83 CPU.
  I enumerated the feasible swaps on the three simultaneous budgets.
  All 387 choices classified identically using the recorded decimals,
  with distance to each compared threshold exceeding 0.000001.
  Rounding nine places across at most 40 entries cannot bridge this.
  Even pricing the missing C cell at zero, the fastest swap deleting
  any chosen case costs 444.64 more seconds (12,32 out, 10,32 and
  26,32 in). Thus retaining the chosen set minimizes this measured
  projection. Even granting any seven removals without price tests
  would leave 73134.10 CPU seconds. Computation on a changed proof
  could differ. S1–10 have no independently timed saving here.
* HeavyTrades at b2173cee2. Take 221 brackets, delete 20 and the
  split on disjoint intervals of the special cell, and the five
  raised cuts of §3.4. The unrestricted old middle must include
  the 21242 ticks. The exact price is

      109·4002/4379 + (5801368+388974387+9278169+3+1547711+236771465+1320238)/1048576
      = 713.489700994 μG rounded up < 713.58.

  The savings are 840 + 1170 + 60 + 67, on separate sweep, rate,
  selection and projected work. This requires the removed rates
  to have no other consumer and selection to fall by the quoted
  amount. Using only the four TradeRanks cuts saves 19 s less.
  Retaining the split with 194 and five cuts saves 2133 instead.
  The implicit 235 sweep saves 811 against 624. The revised 239
  sweep and insertions do not beat the selected total. No alternative
  baseline credits, repeated suffix or fallback credits are added.
* LowBillROI at 06c5aa641. Apply 0.028091 + 0.924123373 once to
  the unweakened retained comparison, leaving 3.626851648 before
  its correction. Use 2353.945792 + 340.13714 for G4. For G5
  allow 47 extra μG on J=2135.5 with changed handoff and use the
  42.53485 s saving. For G6 permit the 27.15 μG change on L=1144
  and optimistically halve 10080. These two increases total 74.15
  inside the 296 difference at the direct balance theorem. They
  require that theorem with the new inputs, not the old fixed
  individual caps. No transfer into the heavy or Product budgets.
  G6.2 is outside the isolated 6000 s. No E or M decoding cost
  or source credit on the time-only path. Choosing S, E+M on
  existing banks, D8 and nine verifier batches gives 118515.09 s.
* NonceVerifierTime and NonceVerifierCone. The matched G8.3
  sample falls from 1940.61 CPU in H to 798.36 in D including
  480.44 system. Take 460.80 from batching, only 120.11/81 from
  the remaining import, then 3.61 for unpack_row. This is high
  memory risk. Vwide is an overlapping alternative. Granting
  every G1 system second for free would still leave 107864.38 s
  in the combined model. Removing imports alone is insufficient.

## Twenty largest observed surviving Product modules

Seconds in C after the cuts above, ranked by CPU. Omit the common
Uniform2752FinalPProduct prefix. Worker estimates for entire bills
above are separate. The four scalar compilation units are old
measurements and need repricing after the store change.

| Module | User | System | CPU | Real |
|---|---:|---:|---:|---:|
| ScalarCellsD | 1747.84 | 52.06 | 1799.90 | 1917.81 |
| ScalarCellsB | 1412.09 | 36.03 | 1448.12 | 1535.48 |
| ScalarCellsA | 1315.24 | 33.00 | 1348.24 | 1430.00 |
| ScalarCellsE | 1288.87 | 36.35 | 1325.22 | 1429.04 |
| FullLowShape4 | 658.40 | 18.77 | 677.17 | 721.07 |
| Cell22_16StepG | 581.66 | 19.44 | 601.10 | 676.02 |
| Cell23_32StepG | 579.23 | 18.32 | 597.55 | 725.43 |
| Cell21_16StepG | 572.58 | 18.59 | 591.17 | 718.75 |
| Cell21_32StepG | 570.49 | 18.24 | 588.73 | 720.89 |
| Cell23_16StepG | 570.77 | 17.72 | 588.49 | 709.32 |
| Cell12_16StepG | 565.23 | 16.20 | 581.43 | 697.55 |
| Cell22_32StepG | 561.95 | 18.47 | 580.42 | 688.75 |
| Cell12_32StepG | 558.81 | 16.10 | 574.91 | 644.45 |
| Cell9_16StepG | 556.00 | 18.42 | 574.42 | 630.37 |
| Cell11_16StepG | 555.72 | 14.23 | 569.95 | 626.72 |
| Cell27_16StepG | 550.98 | 18.22 | 569.20 | 637.23 |
| FullLowShape5 | 530.06 | 15.92 | 545.98 | 594.91 |
| Cell24_32StepG | 528.46 | 12.65 | 541.11 | 599.61 |
| Cell24_16StepG | 523.39 | 12.40 | 535.79 | 587.06 |
| Cell20_16StepG | 516.01 | 14.22 | 530.23 | 632.36 |

## Redesign targets, all zero additional μG

These are required speedups to test, with zero measured credit.
I partition user time and keep system time separate. The cuts
below together would remove 46574.51 CPU s, leaving only about
5175 CPU s for omitted work. They cannot certify the gate.

| Intervention | Base s | Target cut | Risk |
|---|---:|---:|---|
| P1, P4, P5 and fused rounding on cells outside StepG | 53282.96 | 60%, 31969.78 | high |
| P2, P3, P6 on StepG | 16763.23 | 60%, 10057.94 | high |
| Scalar maximum outside the sum and shared survivor totals | 5772.81 | 50%, 2886.41 | high |
| Fewer imports and merged small files against G1 system only | 5534.65 | 30%, 1660.40 | medium to high |

Use CostTasks and ProductCuts at 1430b5574 for P1–6. At each date
enumerate demanded contract addresses. Validate every stored address
and value, checking the exact address on lookup. The raw offer list
depends on x+y but the address still uses both. The earlier estimates
of 1217569 to 943863 leaves and 421985 to 136271 offer lists apply
before pruning. Even eliminating a quarter of work would miss the
60% target. Test shared shifts and a single traversal deriving
well-formedness while validating rounded values. Start on 27,16
and 23,16 at 2839.3 and 2807.9 CPU s across their cell modules.

For the surviving 32 StepG files, 18 distinct loads all have q≥9.
Among the 2002 tuples of sum at most nine, remove k=9. Replacing
(x,y) by (x+y,0) leaves 714 representatives by counting four
coordinates with sum ≤9 and deleting k=9. The guard numerator uses
only k,h,w and q−k−(x+y)−h−w. The denominator is unchanged too.
With common fee bank and validated representative pairs, the guard
tests fall from 3137568 to 629748 plus mapping checks. Alternatively
take the minimum of the actual pair lanes per class before comparing.
A single common numerator below that minimum times the common
denominator bounds every member by monotonicity. This avoids requiring
identical pairs when only guard inequalities are needed. Keep the
well-formedness check on each distinct pair. Use packed subtraction
with the explicit no-carry guard for adjacent lanes and padding.
No extrapolation from guard counts to whole-file time is justified.

Use the ProductScalarStore route at 6263f64d0. Split large scalar
modules for memory first. ScalarCellsD reached 16982622208 resident
bytes, so indiscriminate merging risks the memory gate. Keep any
FullLowShape replacement conditional on an exact row-producing
recurrence and remeasure its 2305.15 CPU s shared FullLow/EBank
bucket. Counting fewer literal bytes cannot establish that saving.
For imports pilot narrow leaves on the shortest files first, with
explicit namespace and instance checks on any merged dependency
group. No shared work may also be credited as a cell saving.

## Reproduction

Run scripts/NonceTimeGate2752.py with python3 -I -B and three
arguments. The first is a directory containing projection/graph.tsv
and cpu from S and H in ResourceLedger. The second is the lead build
directory containing reports/capsplit3_costs.tsv and the corresponding
buildq/builds job. The third is ProductTrades2752.py stdout per
274ff40cd. The script prints input hashes and asserts the digest
of the parsed C time triples. It does no compilation. All worker
figures are hypotheses about the same unchanged costs or the stated
new models. Validation requires one digest and full build, export
and replay timings within the memory and entry limits.

## Concurrent size and memory consequences

Against S after the existing size proposals including S11, keep
the 10177472 B excess. The time choice uses an extra 4096 B
interpreter and saves 268230 B in the separate heavy inventory.
D and RP add 140000 B. Binary saves 15000 B and D16 has no credit.
Thus the net change within those additional inventories is −139134 B
subject to their own baselines. It cannot be deducted from S without
a merged manifest. No extra source credit for V or P here. Heavy
reported component peaks are 6.15 and 3.59 GiB, G5 has a 7.2 GiB
scenario, and the incomplete lane comparator is 8.3 GB. There is
no measured merged V peak. Product D alone is about 15.82 GiB,
above the 10 GiB planning slot. Two such concurrent working sets
without shared pages exceed 24 GiB. Splitting or serializing them
can only weaken the ideal two-core comparison absent a speedup.
