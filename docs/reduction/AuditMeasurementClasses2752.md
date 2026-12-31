# Review of proof and measurement separation

At 74a4d50a8 the counts and budget assignments in StepCensus2752
and MeasurementProtocol2752 agree. All 119 measurements are
pending. The following qualifications concern how to interpret
and close them.

## Independent recount

Run the [checker](scripts/AuditMeasurementClasses2752.py) from the
repository root.

    git show 74a4d50a8:docs/reduction/StepCensus2752.md | python3 -I -B docs/reduction/scripts/AuditMeasurementClasses2752.py

SHA256 of stdout including LF is
`9cab24d8a9aeae83852d9fc78670ac6fa1cc83dd1f9d0420033b71c4bd59aba9`.
The gate tables include three extra columns before class. Reading
class from the right gives the same offset for both schemas.
Identifiers are unique and each parent chain reaches 0.

Of 5034 rows, the proof counts by stage are
0, 0, 7, 1014, 1684, 1450, 760, totaling 4915. Thus seven
proofs block C and 1021 block D. The other 119 rows all have
stage 2 with the protocol link and family as follows.

| Scope | Rows | Group |
|---|---:|---|
| 2.7, 2.8, 2.9 | 4 + 3 + 3 | G3.1 |
| 3.6 | 24 | G2 |
| 6.8 | 13 | G4–6 |
| 7.10 | 7 | G7 |
| 10, 11, 12 | 28 + 20 + 17 | G0 |

Each envelope agrees with the ledger. G4–6 combine to 4718592 B
and 6200 serial seconds. G0 already includes these families.
The 62838.5 second wall scenario cannot be added to their serial
costs. A 15.8 decimal GB peak duplicated gives 31.6 decimal GB
only in a simultaneous disjoint stress case. A two-slot allocation
of 10 GiB each with 4 GiB residual fits the group cap by addition
at each instant. Measuring individual maxima does not bound
residual charges or demonstrate absence of swap.

## Interpretation and corrections

* Keep the dated comparison in 3.6.1.1.1 and the historical
  ScalarCellsD peak at 12.1.2 as baselines. The actionable
  measurements are the new package paths and the peak among
  successful surviving jobs, recording replacements separately.
  Filter successful peaks by status. A maximum over C including
  failures need not be a successful maximum. Two jobs with peaks
  8 and 15.8 GB, only the former successful, suffice to separate
  the claims. The historical success status was not rechecked here.
* A queue-cap rerun at 12.2.3 cannot supply the full group peak
  at 12.4. Keep the integrated run mandatory. Likewise 10.4.3.1
  and 11.2.1.2 can record validation of their parent proofs only.
  Any new mathematical equality needed for a replacement belongs
  in the proof class. A timing record alone cannot establish it.
* Rows 1.6.5 and its three children and 1.7.1 remain in the
  proof counts at this pin. Preserve the target identity and
  axiom obligations even if the execution logs are shared.
* Use the strict source and wall comparisons as specified in
  the census. The gate plan uses inclusive wording for total
  bytes. The strict test conservatively excludes the equality
  case. Record the raw value and the official decision separately.

For each measurement use one immutable revision and manifest,
successful clean build, export, replay, per-job status and whole
group trace. Attach the observed comparison separately from
completion of the measurement. A measured overrun remains a
failed gate. The protocol's stage-2 estimates permit the proof
milestone count while making no claim of acceptance.
