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
