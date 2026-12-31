# Historical reader report coverage

Run python3 -I -B docs/reduction/scripts/ReaderProbeCoverage2752.py.
The scope consists of the 138 Lean paths changed by first-parent
non-merge commits from 6292c654c through 113930c70 inclusive,
plus 21 from 96265cbd8 through a3c9c42c1. The fields files agree
between tips. The audit reads the combined sources at 113930c70.

There are 487 theorem declarations and 487 matching print commands.
Another 19 commands concern definitions. For each file the script
tracks namespace and section boundaries and checks that each
printed name has exactly one earlier local match in the enclosing
scopes. This accounts for the qualified reports on Site.destination,
OwnerFinish.Reads.Agree.values and OwnerFinish.Reads.Agree.packed.
The source scan detects no forbidden tokens in its listed set or
development use of skipKernelTC.

This is a textual audit. It certifies neither compilation nor
the axioms in a compiled declaration. Historical jobs were withdrawn
in the queue cleanup. Check the integrated route through the queue
before relying on those proofs. W21.110 has no cost or savings.

## W21.110 scope check against queue evidence

Of 340 local build manifests inspected, three list
ReaderInstalledHistory2752. This is a merged file outside the
159-file first-parent inventory. One has the corresponding build log
and olean, in P-20261231T015944-primary-a5follow3. Its source
matches 113930c70. SHA-256 digests are
89661235bb5c3167529e07489ac1599322d16a27d7192364d1dc9374a78b85b2
for source and
3483109eefb326ef27b13d1dbeb49e873642c9305a3e469f592550d73c0a49fb
for the log. Under Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
the log reports the following.

| Theorem | Axioms |
|---|---|
| issued | propext, Classical.choice, Quot.sound |
| routed_subset | propext, Classical.choice, Quot.sound |
| routed_mem | propext, Classical.choice, Quot.sound |

The module took 45.65 real, 2.72 user and 5.22 system seconds
with 6831144960 B peak RSS. This only records that specific
module result. None of the 159 audited paths occurs
in those manifests. This log supplies no build result for any of the
487 audited theorems or for the parent job as a whole. No budget adjustment.
