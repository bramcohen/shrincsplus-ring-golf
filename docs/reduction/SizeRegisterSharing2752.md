# Compacting the materialized register-update expressions

## Approach and estimate

The materializer already shares nontrivial subexpressions. It counts
references before it finishes sharing their parents. Some resulting
let bindings have just one remaining use. A raw lexical census of
the 1,060 materialized sites at bundle e
`a466b0d9b90d1145c0b0153420559362e3935010` found 943 single-use
bindings in 480,003 UTF-8 bytes of result declarations. At an
estimated 12 B removed per binding this suggests about 11 KB before
any other change. Register and word atoms can also repeat inside
a single update.

## Worked argument

Read each straight-line sequence of E-valued bindings and its final
result. For a binding used once, substitute its parenthesized
right-hand side at the unique occurrence. Give remaining shared
vertices fresh, shorter local names. For repeated literal register
and constant expressions, add a fresh binding only if its definition
and all references cost less than the original text.

Each operation preserves the expression obtained by expanding the
local lets. This follows by induction in definition order. A variable
refers only to earlier vertices and the new names are chosen outside
the original identifiers. Atom extraction binds a closed expression.
For a direct check, expand the original and candidate separately and
require equal strings. Leave register field order, memory entries,
obligations, stop condition and counters unchanged. No computation
is moved into a new evaluator. The existing reflexivity checks remain
in the source. Text equality after expansion does not by itself prove
Lean elaboration succeeds.

## Reproduction

Use the S2 command in SizeShakeAudit2752 with source
`a466b0d9b90d1145c0b0153420559362e3935010` and the same
reduced root. Run
`python3 -IB docs/reduction/scripts/size_register_sharing_2752.py OLD NEW`
on the resulting venue directory and a fresh output path. Both
directories can then be passed to the pinned check_submission.py.

To probe source elaboration, give the script `--pilot` followed by
the source pin's src directory and the path to an absent src directory
in a separate scratch copy of the build tooling at the same pin.
The pilot copies the source closure and performs the same local
rewrite before minification. Use tools/build.py with PathMergeCode,
FoldRoundCode, ChainDigitCode, PairWriteCode and Alias29DigestGateCode.
This subset does not replace an end-to-end kernel-on check of the
transformed S2 tree.

## Source screen

Measured by running the same result-expression transformation over
the 224 source paths changed in the materializer commit
`3281dac22abdc85f1f972015322b0b939fc94c59` at the bundle pin, 631
of 1,060 result declarations shrink. The pass inlines 943 single-use
bindings and adds 644 local atom aliases. The raw saving is 45,481 B,
including whitespace changes. The five-module pilot contains 13 sites,
11 changed, and removes 1,310 raw bytes. Both figures precede R4.

As a separate ceiling on whole-register update reuse, a lexical
count of the single-line brace expressions starting with
`{ RegFile.init with ` in these declarations finds 941 updates
and 695 distinct strings. All copies after the first add up to
19,867 B before charging arguments and references. Local variables
can differ between occurrences. No extra credit is taken.

## Packed measurement

Using the reproduction above with packer
`17953096b66545ace60eec520c5f2be8699db627`, the pinned venue
checker counted 54,414,479 B before and 54,373,380 B after rewriting,
a measured reduction of 41,099 B. Both trees have 583 entries.
The pass changed 635 of 1,060 sites across 29 files, inlined 943
bindings and added 667 aliases. Different atom lengths after name
shortening affect the profitability test. Both submissions exceed
32 MiB. Full packed elaboration and comparator checks remain gaps.

The pilot described above passed tools/build.py on Lean 4.33.1.
The measured run log contained 18 compiled modules, including
Alias29DigestGateCode, PairWriteCode, ChainDigitCode, FoldRoundCode
and PathMergeCode. This checks the five transformed source modules
with their dependencies, leaving the rest of the packed tree open.
