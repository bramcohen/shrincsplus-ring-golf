# Recovering missing process times from the queue archive

At 2026-12-31 05:30 UTC **7923 of the original 8938 still lack a successful exact measurement**. There are 1015 exact matches. These include all 710 in the previous update and 305 new observations. Only 2457 of the full residual 10380 are now measured.

| Residual group | New exact | Different source | Target blob absent, name only | No successful timing |
|---|---:|---:|---:|---:|
| Added | 14 | 1 | 0 | 262 |
| Signer | 164 | 100 | 0 | 931 |
| R | 15 | 2 | 0 | 448 |
| Fixed | 112 | 7 | 4 | 6168 |
| Total | 305 | 110 | 4 | 7809 |

Counting the 114 name proxies would leave 7809 but conflates different versions. Of these 7809, 7131 have neither a log nor a build-state manifest hit, 660 have only build-state rows without an eligible log, and 18 have errors. A build-state row records intent and cannot alone establish time or success. No additional renamed match surfaced. On the larger 12075-vertex graph 3694 names have at least one successful timing including proxies. The 1695 names outside the residual table are excluded from the recovery count.

For the new 305 the raw totals are 1216.54 user and 1717.31 system seconds. Peak RSS reaches 9040494592 B. All selected rows have one timing record. Exactly 300 selected records have build-state manifest provenance and five use the archived source alone. Summing max(user − 3, 0) + max(system − 6.4, 0) per record gives 362.49 s. Measured residual bodies rise from 4205.56 to 4568.05 s. Replacing just these 305 at a flat 0.58 s each increases that scenario by 185.59 CPU s. Do not add this to a fitted estimate without removing the predictions for those modules.

## Selection rule

Scan every job directory under builds, including completed modules of unfinished jobs. Use logs with modification time through the cutoff and manifest rows with state build. Require an object, process timing and RSS, rejecting errors, abnormal terminations and source conflicts. Prefer the same name and exact SHA256, then matching source elsewhere, then name-only evidence marked separately. Take the lowest combined CPU of successful records within a class and its corresponding RSS. This follows the earlier timing convention and is optimistic. Equal source bytes do not guarantee an identical dependency trace.

## Replay

From the repository run these scripts with Python in isolated mode. TABLE is the table in Untimed2752 (digest checked), GRAPH is the imports report of NonceTimeImports2752 at 736d2e291, and BUILDS is the queue archive. Use fresh output paths.

```
python3 -I -B docs/reduction/scripts/NonceArchiveHashes2752.py TABLE > HASHES
python3 -I -B docs/reduction/scripts/NonceArchiveLogs2752.py BUILDS LOGS
python3 -I -B docs/reduction/scripts/NonceArchive2752.py TABLE HASHES LOGS GRAPH REPORT ADD
```

The report contains exact and proxy timing, RSS, job, source evidence and exception classes. The incremental file follows WholeFresh's five fields, module, CPU centiseconds, user centiseconds, system centiseconds and RSS bytes. Only append it to the older 710. The archive changes over time, especially for incomplete jobs.

| Artifact | SHA256 |
|---|---|
| LOGS | cc0c20e5fdae73595ddc89c85da92c42a5b230c02f81406ed90cccfecc01b742 |
| REPORT | a5b1bbf584f6d150f87d741a179bb90d377ead4d8f0e2c18add7e7c379c96802 |
| ADD | 2ecee228a3b29cd3ce8dced271ab9f582fe7760c10d7438b597f670eb399da4d |

W22.I16 | Replace 305 flat residual allowances with archive matches | stage 2 | astra-w22 | high | this note | 0 μG | 0 B | +185.59 CPU s versus 0.58 flat only.
