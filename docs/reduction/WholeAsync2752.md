# Explicit asynchronous elaboration settings in certificate sources

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WAS | 2 high | astra-w20 | WholeAsync2752.py | 0 | 0 | 0 credit |

All eleven capsplit3 ScalarCellsA through E and FullLowShape0
through 5 contain an explicit `set_option Elab.async false`
before the first recognized theorem. They contain 746 literal
occurrences of `decide +kernel`. A change of process thread
count alone leaves these source commands in place. No such
line appears in any of the three pilots at 4fd523b6f.

## Scope and evidence

Run WholeAsync2752.py with WholeStatus2752 arguments. Read
the archived sources, checking their Git blobs at cae8a714ff.
Of 588 retained successes 583 have the standalone option line.
In 531 it precedes the first recognized line beginning with
theorem, lemma or example, optionally private. These 531 cost
80568.35 CPU s historically. They have a single namespace
opening before the setting and end with its matching named
terminator. No second Elab.async token occurs in these files.
Fifty are shared donors costing 7253.39 CPU s. This lexical
test does not establish actual thread occupancy or how much
work inside a single command can be parallelized.

All 651 sorted report rows hash to SHA256
05bb6ebe34f93b65ded1256538efed673ce367dc0cfa7bae1ea0b77f27729a3d.
Space-separated fields are name, retention, olean present,
source blob, equality, CPU centiseconds, setting count,
true setting count, recognized declarations, declarations
before the first setting and kernel decision occurrences.

## A conditional obstruction for the serial launch plan

Take just the nine **successful** mandatory singletons above.
The shared Product budget of 8930.18 reproduces the sum of
its donor rows, so those nine carry 6774.91 s in the unchanged
model. Exclude C and E from this idle witness. Suppose these
nine processes each average at most one CPU and every other
body may use two. At most one process is running by WholeSerial.
Consequently their body intervals consume at least 6774.91 s
of idle capacity. For flat C56 at n serial 9.40 s launches,

    wall ≥ 9.40 n + (60640.995204 + 6774.91)/2.

Even WSR283 needs 36368.15 s, WSR371 needs 37195.35,
WSR499 needs 38398.55 and WSR529 needs 38680.55, rounded
down. At 283 launches even a uniform 0.53 s launch discount
would leave 36218.16 s. This obstruction needs either a
changed proof cost, changed startup, concurrent use of
the second core or a measured change in the occupancy
hypothesis. Replacing these proofs changes the calculation.
Test memory as well as CPU before enabling more parallelism
on certificates already near the process limit.
