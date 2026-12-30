# Reducing repeated import loads on the security route

This is a proposal for review. No source imports are changed.
The replay is [ImportTrim2752.py](scripts/ImportTrim2752.py).
Its inputs come from the build queue. It neither starts Lean nor
checks an edited file. Only a queued rebuild can validate an edit.

## Ownership and minimum closure

Take one coherent build manifest. Index each module by its name and
trace. Use the matching version 5 Lean reference index for its direct
imports and its resolved constant references with nonempty usages.
Ignore local variables and self-references. Charge file sizes from the
corresponding compiled objects, once per module regardless of how many
paths lead to it. The unit here is mapped project object bytes. Shared
pages, disk caching, the toolchain and the incremental cost of opening
a file can make elapsed time quite different.

Let C(m) consist of m and all its old project ancestors, with edges
directed from a module toward its imports. Let U(m) be its observed
project owners plus any protected project imports. The build must
have U(m) contained in C(m) minus m. Retain special imports and
protect roots and aggregation modules against silently losing their
entire interface. Treat missing or inconsistent evidence as incomplete,
never as evidence for removing an import. Preserve direct external
imports and report any external surface that a replacement would lose.
The model is for ordinary transitive imports. Private, meta and import-all
paths require separate review.

Compute D(m) = {m} union the D(u) for u in U(m), dependencies first.
By induction D(m) is contained in C(m). Any simultaneous rewiring
preserving every required owner path contains D(m), by concatenating
the required paths. To attain this lower bound, keep just those
u in U(m) that are not in D(v) for any other v in U(m), plus the
protected direct edges. Every omitted owner is reached from a maximal
one because the graph is finite and acyclic. An unprotected maximal
owner must itself be imported to attain this closure. An intermediate
that reaches it would be a required ancestor above that maximal owner.
Thus the resulting frontier is also minimal in edge count among
plans attaining this minimum closure. Preserve original order among
retained imports. Explicit new owner imports may replace a broad facade.
This is not minimum set cover restricted to old import lines.

Report original imports separately from the proposed frontier. An
old import with no intersection between its closure and U(m) supplies
no required project owner. A direct import may also be redundant
because another retained path supplies it. Distinguish these cases
from a replaced facade with uniquely used descendants. For a diamond,
dropping one arm never saves the common ancestor while the other
arm still needs it. Compute closures by set union, not by summing
the sizes of whole arms.

## Ranking and validation

For a module compiled r times, charge r times the bytes of
C(m) minus D(m). Count compilation attempts that actually started,
not cache links or skipped dependencies. With one compile per module
this is the cold-build estimate. The sum is exact in this model for
the simultaneous proposal, not the sum of separate edit effects.
A downstream module with unchanged direct imports may benefit from
an upstream change. Report a second, standalone estimate for editing
m only, using old ancestor closures under its proposed imports.
That estimate is local to m and excludes downstream effects.

An index of source references is not a kernel dependency trace.
Instances, simp sets, syntax, generated declarations, notation,
environment extensions and names used only through tactics can be
absent. An umbrella import may intentionally export a public API.
A replacement may also change elaboration by changing import order.
Review these separately and validate the full affected route in the
build queue after approval. The replay fixture checks the graph
algorithm only, without reading project source files.

## Running the report

Run the small replay with
`python3 -I -B tools/replay_notes.py ImportTrim2752`.
It checks a diamond with uneven reloads, a missing index, an
external dependency, a pinned interface, an owner that must be
introduced after another module drops it, and all 729 assignments
of absent, used or unused edges to an ordered four-node graph.

For a queue-produced route manifest, run

```sh
python3 -I -B docs/reduction/scripts/ImportTrim2752.py \
  --manifest "$JOB/MANIFEST.tsv" --cache "$CACHE" --out "$OUT"
```

Use a fresh destination. Without roots the report covers the entire
manifest. Repeat `--root Name` for a union of closures and `--pin Name`
to retain a module's direct imports. An optional `--history JOB_DIR ...`
counts completed invocations with a module log and a build row in
each distinct queue job directory, including failed compilations.
The same module name counts across traces. Modules with no such
observations receive zero weight. For cold-build estimates omit it.
The cache layout is the queue's trace-indexed fresh directory.
Indexes and objects must match the same manifest trace. The tool
does not look for a newer object with the same name.

Read ranked.tsv for the simultaneous ranking, standalone.tsv for
the local ranking and proposals.jsonl for machine-readable arrays.
The minimal column retains external imports and explicitly restores
any vanished direct external roots inherited from old ancestors.
These external names do not contribute to project byte scores.
The unused column ignores protected edges and tests observed owners.
The drop and add columns are changes to project imports, including
replaced facades. Missing records suppress changes in affected
closures. Roots that reach an incomplete record cannot give a full
inventory. Reject any such incomplete report as a closure estimate.

## Static route estimate without build artifacts

For planning before a complete queue manifest exists, use a second
observation model. Read tracked text at a pinned revision, restricted
to the library globs in lakefile.toml. Follow the import header lines
from the supplied roots. Strip comments (including nested comments)
and strings. Match the final component of each declaration against
identifier components in the consumer body, restricted to its old
ancestors. Retain all possible owners in a collision, including for
field notation. This intentionally overcounts common short names.
Treat anonymous instances, global attributes, syntax and opaque
inputs as risks. Pin their carriers rather than delete a path on
negative lexical evidence alone. Preserve unavailable project leaves
at the boundary and show which closures reach them. This is a text
estimate, not a check of whether a Lean import is valid.

Apply the same frontier proof to these observed owners. Weight known
modules by UTF-8 source bytes and opaque leaves by recorded bytes
where available. For each module m use the number of distinct route
modules whose original closure strictly contains m as a reload proxy.
Compute those reverse sets from roots towards dependencies by union
of each parent's set and the parent singleton. A shared descendant
counts once regardless of how many paths reach it. In particular the
proxy for a root with no importers is zero. Rank standalone candidates
by local removed bytes times this count. Also report the simultaneous
ranking. These proxy scores are for prioritization and are not
additive predictions of whole-route savings. A descendant may still
load an object through another branch. Keep snapshots separate since
the same module name can denote different source on the two branches.
