# Apple replay of the production history tables

The warm replay on Apple silicon passed 945 Lean modules, including 207 generated replacements. Every logged SHA-256 matched the source replayed. The log scan found no panic, placeholder axiom or error diagnostic. The [measurements](Uniform2754ChainFootprintFullAppleMetrics.jsonl) retain one resource record per process.

| Measure | Result |
|---|---:|
| CPU seconds including process startup | 8,994.14 |
| CPU hours | 2.4984 |
| Peak bytes in one process | 13,783,908,352 |
| Peak GiB | 12.837 |
| Processes above 11 GiB | 1 |

The largest process was Uniform2754PairedLowRun28B2At64. This is one subset with existing dependencies and four local worker threads. It does not determine the duration or size of a clean submission replay.
