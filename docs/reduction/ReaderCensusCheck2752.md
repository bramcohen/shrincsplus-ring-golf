# Reader census transcription check

Run python3 -I -B docs/reduction/scripts/ReaderCensusCheck2752.py
in a clone containing both 48f61e246 and d15d56ab9. It matches all
109 reader entries to distinct project entries. It checks owner and
stage on the reader side, risk and note references on both sides,
and the three price fields. It does not add the alternative scenarios.

The check uses four explicit aliases where the master identifier
and the beginning of the title both differ. W21.06, W21.07, W21.47
and W21.52 correspond to 10.8.44, 10.8.36, 10.10.88 and 10.8.19.
For W21.52 it compares the reversal amount with the rejection text
and verifies zero master credit. W21.44 is quoted in ticks in the
master and in units of 1/1048576 μG in the reader record. For W21.60
and W21.92 the master cites later commits for the same notes. The
script checks ancestry for both. No prices change.

## Second comparison

The same script checks the 113 entries from 572f664c4 against
19369bcf0. Every key corresponds to a distinct master entry.
The two additional later evidence references are W21.109 at
060b80020 and W21.111 at d732e7153. Both ancestry checks pass.
The W21.52 rejection and W21.44 tick representation are unchanged.
The script reports 113 matched rows and four later evidence
commits, with no disagreement on prices.
