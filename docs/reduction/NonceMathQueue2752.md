# Small queue jobs and Mathlib reach

Freeze the queue at job names before 20261231T044000, stripping the priority prefix. Use successful individual logs with an object, an archived source of at most 4096 bytes, one timing record and peak RSS. Source length proxies body size. Trace imports through the job's own source copies and the external graph of NonceTimeExternal2752. Ignore missing branches only when another branch already witnesses Mathlib. An unresolved route without such a witness is unknown. The header reader uses the first 16 KiB, assuming the imports fit. The measured set need not belong to today's root closure.

Separate early and late launches at 20261229T210000, an exploratory split around the observed timing change. Entries are component medians in seconds. Total is the median of per-record sums.

| Window | Mathlib | Records | Names | User | System | Total |
|---|---|---:|---:|---:|---:|---:|
| Early | no | 237 | 215 | 0.56 | 2.22 | 2.88 |
| Early | yes | 1133 | 854 | 5.47 | 17.67 | 23.42 |
| Late | no | 7 | 7 | 0.28 | 0.66 | 0.94 |
| Late | yes | 1546 | 881 | 3.59 | 7.12 | 10.85 |
| Late | unknown | 3698 | 2084 | 3.38 | 6.37 | 9.805 |

The late gap is 3.31 user and 6.46 system, 9.91 combined by median total. The RSS medians differ by 6192488448 bytes. At 1024 bytes the late comparison is 3.085/6.885 against 0.165/0.375 with only two controls. The 4096-byte late controls span three jobs against 81 exposed jobs. No control in this size band is an exact main-closure match. Across both windows just six jobs at this cap contain both classes. Their median within-job system contrast is 15.9775 seconds, dominated by the early regime. Library breadth, project dependencies, concurrency, and tactics vary. No syscall attribution follows. Do not subtract 9.91 from a 9.4 launch or assume importing Eval costs as much as importing all Mathlib. Use 9.4 only as a full-launch upper sensitivity in that model.

Run scripts/NonceMathQueue2752.py with the builds directory, external graph, fresh records and fresh direct-match paths. Run scripts/NonceMathStats2752.py on records, SHA256 61315ad6d3c0e70b33b01bc792c6f57ecf8907cd00f8b28e0449b2bac0e5ce1d. Archive retention may change the sample. All work uses existing logs and metadata.

W22.I5 | Small launch contrast | stage 2 | astra-w22 | high extrapolation risk | this note | 0 μG | 0 B | 0 CPU s credited.
