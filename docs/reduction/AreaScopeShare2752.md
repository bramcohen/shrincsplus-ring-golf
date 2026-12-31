# Common opening commands within the frozen order

For window780, retain the file order, boundaries between bundles
and each original namespace. Within each bundle compute the common
initial command list at every adjacent pair in ChainRim excluding
BinsU or within Outside. Require identical namespace text. Stop
before any command except open or set_option, including before
a local option ending in " in". Exclude all Section commands
and do not charge the namespace itself. Missing files, size
mismatches and other families break the run.

The common prefixes are simultaneously realizable as nested
sections. At a boundary pop the old suffix down to the common
prefix then open the next suffix in order. A zero credit edge
may restart the entire scope. Equivalently partition the run
at the shortest common prefix, and recurse inside it. The
internal nodes of this ordered tree have at least two children,
so at most one extra section pair per retained adjacency is
needed. Isolate each body in its own section, close local
scopes before moving on and leave its axiom reports in place.
Every body therefore sees exactly the same opening text in
the same order. Confirm resolution in the final bundle,
especially later extensions of namespaces and private names.
Drop incompatible pairs if validation fails.

Run `python3 -I -B docs/reduction/scripts/AreaScopeShare2752.py window780.tsv sizes.tsv`
using the frozen manifests with digests checked by the script.
At 315d20a4c the output SHA256 is
`10abc0147073fd01d1fd9182b1a15e45dca69e745d2286f6db4b7d0e7a317cde`.

* G9.4 ChainRim has 66 retained adjacencies, saving 13732 B.
* G9.7 Outside has 86, saving 5351 B or 4548 B after debiting
  15% for SourceStructure row 9.

Both numbers already deduct 32 B per adjacency for local
scope commands. Neutral 0 μG and 0 s, medium risk.
These families are excluded from the repriced ReaderOpen
and spacing passes. With RimBucketShare replacing all of
SourceStructure row 18, take 18280 B combined, conditional
on keeping the order. No BinsU headers or namespace credit.
