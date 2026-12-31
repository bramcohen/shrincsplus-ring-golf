# Section 7 resource estimates and a lossless table option

## Allocation

The register at `d8f692a55` assigns G7 to this family. Signer
completeness, termination and compression each retain their own
threshold. They incur no separate μG charge against the security bill.
In particular the key and tail terms use the completeness allowance
of 2⁻¹²⁸. The moment limit is 65536. Changing the representation below
changes neither quantity. Count the cost of the successful-call floor
in the consuming security argument only once.

For a separate scenario run
`python3 -IB docs/reduction/scripts/SignerClosure2752.py --census BUILDS --ledger`
where BUILDS holds the three dated shared job directories named in the
script. Append `--assignments` to see each module, blob, nearest citation,
size and available measurements. The projection is the static increment
in SignerCensusEstimates2752 at 14c47cd85. Assign each source to the
closest citing root in Section 7 at 7525471ec by import distance, breaking
ties by table order. Assign the four extra roots last at distance zero.
Separate the 64 potential group 3.1 paths and the three HT child-table
families. The rows below partition one scenario. Do not add them to G7.

| Row | Files | Source B | Successful samples | Sample seconds | Planning seconds | RSS samples | Largest observed GiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| 3.1 overlap | 64 | 381539 | 20 | 771.87 | 2534.95 | 20 | 5.9964 |
| 7.1 | 2 | 6494 | 1 | 20.26 | 60.33 | 1 | 3.3507 |
| 7.2 | 171 | 1489784 | 24 | 1072.37 | 6962.66 | 25 | 5.9753 |
| 7.3 | 342 | 1408988 | 2 | 91.22 | 13715.02 | 2 | 6.6172 |
| 7.4 | 78 | 580153 | 17 | 789.51 | 3233.78 | 17 | 6.2451 |
| 7.5 | 308 | 1290409 | 18 | 633.07 | 12253.37 | 18 | 6.3375 |
| 7.6 | 232 | 1414620 | 56 | 2252.27 | 9304.59 | 56 | 6.8680 |
| 7.7 | 269 | 1372706 | 49 | 1360.15 | 10175.55 | 51 | 6.4932 |
| 7.8 excluding tables below | 1521 | 7826033 | 415 | 17701.78 | 62019.20 | 421 | 7.2156 |
| 7.8.5.5.1 | 4 | 609849 | 0 | — | 160.28 | 0 | ? |
| 7.8.5.5.2 | 7 | 1078688 | 0 | — | 280.49 | 0 | ? |
| 7.8.5.5.3 | 4 | 587911 | 0 | — | 160.28 | 0 | ? |
| 7.9 | 91 | 592615 | 5 | 170.43 | 3616.45 | 5 | 6.4951 |

Planning seconds use the 40.07 s median of 607 successful observations
for each missing module. This is a sensitivity scenario for the current
split. It treats small wrappers and large generated files alike. The
observations are elapsed process times under shared load and omit
separate replay. For W2 after the proposed overlap deduction the samples
alone total 24091.06 s. The scenario totals 121942 s for 18258250 B.
RSS samples include failed runs. The remaining modules have unknown
peaks. Use the 10 GiB process target in G7 for planning. The allocation
of 1400 s and 2097152 B needs redesign even before missing proof glue.

## Trade at 7.8.5.5

Run `python3 -IB docs/reduction/scripts/SignerRowRuns2752.py`. At
7861ba0a8 the script parses all 23 literal row lists in the twelve
Uniform2752LowTables part files. Replace consecutive triples by runs
(length, first index, first amount, increment, line index). Greedily
extend each run while the line index is unchanged, the indices are
consecutive and the amount has constant first difference. Singleton
runs have increment zero. Check exact expansion against every original
tuple and exact reserialization against each original list.

| Stage | Rows | Runs | Literal B | Run expression B | Gross saving B |
|---|---:|---:|---:|---:|---:|
| HT2 | 15593 | 173 | 588692 | 9532 | 579160 |
| HT1 | 27698 | 328 | 1042304 | 18324 | 1023980 |
| HT0 | 14996 | 149 | 565943 | 8303 | 557640 |
| Total | 58287 | 650 | 2196939 | 36159 | 2160780 |

Allow 16384 B for the shared decoder, checks, proof and generator
changes. Net estimate 2144396 B. First option uses unroll in exactly
the existing Cert.linear rows argument and keeps the original checker.
This may increase evaluation time. A second option checks each run's
endpoints to derive the same rowsOKd. Maintain the previous index and
amount. Compare them to the first row of each nonempty run. The other
indices increase by one and the amounts by a nonnegative increment.
Check the lower bound extra at the first row and the cap at the last.
Check line index once and finish at n. By Uniform2752ReuseLines.Line.bill
the two sides at offset t are

    intercept S + slope m ((first + t) S + overhead)
    (initial + increment t − extra) scale S.

The first-amount bound removes truncated subtraction. Both are affine.
For length greater than one multiply the first endpoint inequality by
length − 1 − t and the last by t. Add and cancel the positive length
minus one. For a singleton use its only check. Induct on runs and then
their lengths to obtain rowsOKd from any valid preceding boundary.
The script checks these endpoint conditions with S = 2⁶⁴, as in the
tip arrays, and cap 2⁹⁶. The missing Alias29SearchCost source remains
an integration dependency. The generic argument works at any S.

The new checker would test at most 1300 bills instead of 58287.
The full table still has to expand for parent lookups and checkLines.
As a rough sensitivity estimate, if the row checks take one tenth
of the 601.05 planning seconds across these files and the new proof
and decoder take 20 s, the saving is about 39 s. At zero row-check
cost the same assumptions lose 20 s. No matched timing sample exists
for these files. Prioritize bytes, measure a large part and its parent
before any rollout, and keep the original bounds and table shape.
The two options are alternatives and cannot both claim the savings.

## Direction and compatibility

The register labels 7.8.5.5 as spend at zero μG. A positive change spends μG
and a negative change buys μG. Reconstructing the very same table
has change zero in both directions. In a combined plan add this
saving once if the 23 literal lists are still present. A competing
encoding of the same lists must be compared against a common
baseline. If a tighter bound changes any row, rerun the endpoint
and size checks against that table before adding its saving.

Two apparent sources of margin have no transferable value here.

* SignCallFloor2752 at 7861ba0a8 gives 3219371 calls before
  weakening to 3217187. Against 3115009 positions per issue the
  surplus rises from 102178 to 104362. ReaderCrossChecks2752 and
  AuditNonceWinning2752 at b53e92337 use only the remaining room
  for Q − 6. Both bounds discharge the same inequality, even at
  zero issues where the increased coefficient contributes nothing.
  This does not lower the security bill.
* The conditional estimate 65517.501596 in SignerPriceCheck2752
  leaves over 18 units below the signing moment ceiling. Those
  units belong to the moment check. Neither security cap changes.

For pairing, require a common bill and baseline, compatible proof
choices and disjoint cost changes or a fresh combined estimate.
Sum signed μG changes within each constrained bill before testing
its cap. Sum source and time deltas with the same sign convention.
A missing time estimate leaves the time comparison open. Peak memory
still needs per-module checks. This section has no priced buy to fund
a spend elsewhere.
