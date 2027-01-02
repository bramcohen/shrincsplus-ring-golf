# Keep release accounting outside the Lean proof estimate

W21.102 tests the paper prices in 2b56c6e2c. Keep every
resource check in the census. Distinguish proving a property
of the submitted system from accounting for the cost of
checking that system at a particular revision.

## Scope

* 5.10 covers counting manifest bytes and assigning each
  shared path once. 5.11 covers recorded elapsed time and
  hypothetical per-file allowances. 5.12 compares peaks
  and converts resource units. Each statement concerns
  submission artifacts or their planned measurement.
* 7.10.1.1–5 and 7.10.1.7–11 cover historical closure
  estimates and overlap accounting. In particular 7.10.1.10
  distinguishes the two conditional roots from the supplier
  for accounting purposes. The underlying supplier still
  needs its own proof. 7.10.2.2–3 and 7.10.3.2–3 compare
  observed times and peaks with limits and count coverage.
* Leave the stage 2 actual measurements, all named Lean
  obligations and all referenced support files in place.
  Keep the stage 4 paper arguments for the accounting
  methods. Only their extra estimated Lean files are at
  issue.

Assigning each file to the least section index among its
consumers partitions the finite union of files. Existence
follows from nonempty finite incidence and uniqueness from
the linear order. Summing byte counts over these disjoint
parts counts each file exactly once. Applying this rule to
the packaged manifest is external bookkeeping, including
matching each byte count to the packaged revision. Neither
this identity nor any historical timing comparison supplies
a premise about an admissible reader. They cannot replace
the full integrated run, export or kernel replay.

## Price

Run python3 -I -B docs/reduction/scripts/ReaderAccounting2752.py.
It checks each current G-Wire and R-Cert tag in this scope.

| Group | Stage 4 rows | Layout B | Combined proof CPU s |
|---|---:|---:|---:|
| 5.10 | 10 | 7424 | 2.080 |
| 5.11 | 8 | 6032 | 1.690 |
| 5.12 | 7 | 5104 | 1.430 |
| 7.10.1 | 10 | 12650 | 5.090 |
| 7.10.2 | 2 | 2530 | 1.018 |
| 7.10.3 | 2 | 2530 | 1.018 |
| All | 39 | 36270 | 12.326 |

Give these rows a zero incremental proof tag if the checks
stay external. The reduction from the combined development
price is 36270 B and 12.326 CPU seconds, zero μG. Under a
30% kernel share paid once in comparator replay, allocate
8.6282 seconds to elaboration and 3.6978 to replay. Those
two amounts sum to the one combined reduction. If the
replay budget is held fixed independently, take only the
elaboration part there. No separate export, launch, file
header or monitoring reduction. Recompute after any change
of operation rates or if an accounting proof becomes an
actual Lean requirement.
