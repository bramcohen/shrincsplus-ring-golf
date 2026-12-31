# Scoring the queued whole-cell trial

For primary job P-20261231T063212-primary-scalar1 at
ef4b2500eb4d308cf51a2b24e04eb9c177b181bf, use
`python3 -I -B docs/reduction/scripts/ScalarReport2752.py DIR`
on the completed private build directory. Keep stdout private.
Run --self-test in place of DIR to check the source fingerprints,
probe census and synthetic log cases without queue artifacts.

A passing report requires the job summary to show zero failures and
no private inputs. For each target require a fresh build row, file
and manifest matching the SHA256 from ScalarPieces2752, a matching
nonempty trace, nonempty olean, unique timing record, peak RSS
strictly below 8000000000 bytes and no abnormal termination or
memory exception. Match the multiset of reported theorem names
by final component to the commands in that file. Accept empty
dependencies or subsets of propext, Classical.choice and Quot.sound.

Expect 256 reports across sixteen pieces, 47 in the two parents
and five in ScalarAllV2. The parent reports intentionally repeat
cellScalar_ok for all 16 cells. A missing or cached result cannot
supply a fresh measurement. Inspect failed targets individually
even when the overall job failed. Recheck any missing artifacts
with primary before attributing a failure to the source.

The self-test passed on all 19 source hashes and 308 probe commands.
It also rejected peak RSS equal to the limit, a memory exception,
a duplicate name replacing a different probe, an unexpected axiom
and duplicated timing records. These are parser tests only.

The self-test also compares each C and E family's theorem declarations
with its probe names using multiplicities. C has 143 distinct theorems
and 151 commands. E has 144 and 152. The only duplicate names are
the eight cellScalar_ok names in each family. In particular all 120
previously unprobed names per family occur in the new pieces.
