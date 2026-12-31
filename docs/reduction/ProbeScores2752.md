# Comparing fresh launches with frozen prices

Use scripts/ProbeScores2752.py with mode `fortyb`, `forty` or `pilot`, followed
by a tab-separated measurement file and optionally a second file for
the paired rerun. Take each file from one thread setting. Use these
seven columns in order.

    module  source  wall  user  system  peak  status

For [the forty](Untimed2752.md) give the full Git blob ID verified
against 70f8e96eeb for the replacement batch (`fortyb`) or
7804c3cce7 for the original (`forty`). Both modes pin SHA-256
of the sorted lines of module, space, full Git blob and LF.
Use the same frozen prices in both modes. For [the pilot](MeasurementProtocol2752.md)
give the SHA-256 of each wrapped file as in WholePilotReport2752 at
7d5042a9a. Use seconds for the three times and bytes for peak RSS.
Only mark a row `fresh-pass` after checking the source, successful
fresh compile, output artifact and axiom report. In TSV mode the script
checks only the supplied fields. Record failures and
cached jobs separately. Incomplete batches have no aggregate score.

The fitted prices printed to milliseconds sum to 470.862 s. The
flat alternative gives 23.20 s. The pilot body prices sum to 74.82
and 248.12 s. Compare these to the sum of the individual clipped
bodies. In each row remove up to 3 user seconds and up to 6.4 system
seconds independently. Never shift unused credit between components
or rows. For example 2 user seconds and 8 system seconds give 1.6
body seconds. For the pilot use the absolute error of the total
as specified in §11.8. For individual modules also report the mean
absolute error and root mean square error. The signed error is
prediction minus observation. The paired deltas are rerun minus
baseline, with the same source in each pair.

If the forty observed bodies total B, replacing just their printed
prices in the initial projection gives approximately
17,643.54 − 470.862 + B. Rounding the forty inputs to milliseconds
can move their sum by at most 0.020 s, in addition to the rounding
of the initial total. The other 8,188 prices stay fixed. This is
a sensitivity calculation without extrapolating the selected sample.
The sum of process walls does not give elapsed verifier time, and
a process peak cannot certify the group memory cap.

## Direct queue check

For either forty mode a job directory can replace each TSV.
The script reads the manifest, build summary and files in that
directory. It requires a successful summary, all forty entries
with state build, matching source and trace, nonempty olean and
one timing and peak per log. It matches printed declarations to
the source commands in order and checks the reported axiom sets
against propext, Quot.sound and Classical.choice. In the replacement
sources 24 files request 34 reports and 16 have no such commands.
Silence on a file with no commands supplies no axiom evidence.

The script checks the batch of source IDs before reporting costs.
For a paired run verify the thread settings separately. Pilot
jobs remain under the three-directory check of WholePilotReport2752
before TSV conversion.
