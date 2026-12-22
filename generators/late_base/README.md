# Prerequisites for PrefixProofAggregate

Run `timeout 90 python3 -B generators/late_base/generate.py OUT` from the
repository root with Python 3.10 or later. The driver uses a temporary
directory, verifies all 26 files against SHA256SUMS and publishes only those
files. The generated sources belong on the Lean search path alongside the
Fit tables.

| Script | Modules | Inputs and checks |
|---|---:|---|
| shapes | 11 | Enumerate the interval graph, then check 310 coefficients by a second sweep. Heights 10 and 11 use the split proofs in src. |
| ticks | 2 | The two 36-row tick proposals list loads 3–28 for each date and width. The script checks both totals and specializes the proof in Uniform2754ChainLateProof. |
| scalar | 4 | Compute coefficients, rank and grouping from UniformSum.json and the invoice in Alias29PinAllInvoice. |
| orbit | 5 | Generate first-overlap interval witnesses for loads 29–73 against Alias29WaveNumbers. |
| repair | 4 | Pack the visit coefficients by block and degree, emit the two gap schedules and compute the layout recurrence through height eight. |

The JSON inputs are candidate numbers recovered from the development
tables. The hashes check reproducibility. The Lean consumers check the
arithmetic and proof obligations.

## Incomplete series

Run `timeout 90 python3 -B generators/late_base/generate.py OUT --series`
to include 30 more files checked against SERIES.sha256. This option adds
the two historical offers required by Uniform2753ScalarCost and calls
the existing Uniform2753SidesGen.py for all 28 gaps. The CSV inputs give
the pooled proposal, the revised tail schedule from load 20 and an
independent check on the difference per load. These earlier schedules
are used by imported lemmas. The final direct charge uses DirectFees.

Uniform2754LateIncompleteSeries also imports the low-load prefix tables
from the late_direct generator and the Fit prerequisites.

The same `--series` run also generates Uniform2754ChainCompactWindowBank,
checked against WINDOW.sha256, for the weighted projection. This brings
the combined output to 57 modules. The generator computes the center
counts from Alias29ContactsRanks and checks each power sum against the
cardinality recurrence.
