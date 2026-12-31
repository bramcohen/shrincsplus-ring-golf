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
