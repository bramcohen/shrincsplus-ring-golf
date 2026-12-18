# Shared calculations for the 2,753-byte candidate

The flat calculation matched the existing numerical replay byte for byte on all 66 load and width pairs. The independent check gives 70.224963 μG for date 32, 18.723232 for date 33 and 4.074554 for the projection. The total of 93.022749 leaves 77.782700 μG **within the late allowance**. The workbook already reserves that allowance, so this result adds nothing to the global margin.

On the development machine the collapsed run took 864.40 seconds elapsed and 725.71 CPU seconds, with 475,480,064 bytes peak RSS. These are C++ times. They do not predict Lean verification time.

## What Lean has established

- FlatFee, FlatPage and FlatDiagonal justify summing weights before multiplying by a price that stays constant across the summation index.
- FlatCheckpoint and CachedPage connect the resulting lookup to the checkpoint interface. CachedPilot checks 16 sample entries for load 7 across eight phases.
- PriceFamily checks all eight dates against one polynomial per row. PriceFamily.py writes the load-specific inputs. A single last-row test at load 28 checks the expensive case separately.
- SharedBill and SharedClose combine three widths under a common batch. Their hypotheses still require the actual prefix checks, projection, envelope and side bounds.

## Reproduction

Use the same width-independent joint.in and the 66 ordered input CSV files as JointReplay. Run the executable with --collapsed before the data directory, followed by 28 and the CSV paths. Compare stdout against the ordinary common-width replay. Run Uniform2753JointCheck.py with joint.in and the resulting stdout file. A byte comparison checks agreement between implementations. Only the Lean obligations can certify the prices.

WidthFold proves envelopeFold, projectionFold and foldPrice. These allow summing over widths once per load and block before the date-specific division. Uniform2753FoldCheck.py takes the same two arguments as the joint check. Moving the maximum inside the sum over loads would lower the late margin to 32.121853 μG. Keep the shared maximum unless the simpler proof is necessary.

## Reading the load table

Workbook rows 545–573 track three different checks. Lookup means Lean validated the date tables. Widths means the two normalized numerators match the replay. Row bound means the ledger inequalities follow given the specified amounts and factor vectors. Actual prefix verification remains necessary even when all three columns pass.

FoldLedger.py rounds up each load's projection and each open column in ticks. FoldTotals certifies the column sums and the comparison with the cap. The total rounding cost is 10.483670 ticks, about 0.000010 μG. Use the shared-factor joint.in and matching collapsed stdout for both FoldLedger.py and FoldCheck.py. With UNIFORM2753_TRACE=1 the C++ replay writes diagnostic rows to stderr for the Lean transition pilot.
