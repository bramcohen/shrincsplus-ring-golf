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

### Static replay

Run from the repository root with both commits present. These read
Git objects without switching branches. Each output directory must
be new.

```sh
script=docs/reduction/scripts/ImportTrim2752.py
main=9e49e37411e82af919109d37cd6b01186480f8ca
side=cae8a714ff12afbe5e04d2c7ca754b8be88a2c0f
python3 -I -B "$script" --revision "$main" \
  --root SecurityClose2752 --root SecurityBands2752 --out "$MAIN_OUT"
python3 -I -B "$script" --revision "$side" --signer-since "$main" \
  --root SignLogCapSubmission2752 --root SignLogCompleteRows2752 --out "$SIDE_OUT"
python3 -I -B "$script" --combine "$MAIN_OUT" "$SIDE_OUT" --out "$REPORT"
```

The integration scope deliberately includes changed SignLog modules
and changed modules spelling SignerLog.sub or opening sub from that
namespace, computed from the merge base. This includes side proofs
not yet wired to a single final theorem. The concrete root lists
are in roots.txt. Both snapshots retain the unavailable excluded
leaves listed in tables/EXCLUDED.csv. That is a boundary in the
source graph, not a claim those modules themselves have no imports.

For simultaneous edits use minimal, drop and add. For independent
review use standalone, local_drop and local_add. These two frontiers
can differ even when their standalone byte estimates agree. Suppose
L imports A and B but only uses B. A consumer of L also uses A.
It can keep L alone for an isolated edit. In the simultaneous plan
it needs A explicitly because L drops A. The objects column lists
the project modules lost from this consumer's closure by an isolated
edit. For real sizes, sum the bytes of those objects, not the bytes
of the consumer. The combined report deduplicates module names using
the larger local score, breaking ties by the first supplied snapshot.
It records the winning revision. This avoids adding two estimates
for overlapping routes.

The static mode also protects any module with project imports and
no lexical owner. Two concrete examples are Alias29PkCore and
Alias29PkMath. Each is a deliberate aggregation point with no
declarations of its own. Merely retaining modules with global
attributes would have broken that intent. The fixture tests an
aggregation point where one import carries a global effect and a
second import does not. Both stay. The unused column treats the
protected effect carriers as required, so this column is a lower
estimate of unused imports. Lexical matching can still miss implicit
dependencies or fail to see a public aggregation intent in a file
that also contains declarations.

The compact report is a list of alternatives to review. In
particular, a high score may entail replacing one broad import
with many narrower imports. Prioritize local_drop with empty
local_add when trying a small first batch. Do not concurrently
apply several independent standalone proposals without checking
their joint reachability. The simultaneous frontier addresses
observed owners only and still needs queued verification.

### Recorded static run

| Snapshot | Roots | Nodes | Excluded leaves | Changed project headers proposed | Positive standalone scores |
|---|---:|---:|---:|---:|---:|
| Main | 2 | 9,497 | 485 | 2,727 | 1,282 |
| Signer | 870 | 11,562 | 485 | 3,532 | 1,564 |

The combined shortlist contains 100 consumers and 1,979 distinct
objects removed across those alternatives. Three candidates only
delete imports. Six reach excluded leaves. SHA256 of top100.txt is
`074ebb0e07dfe1900dbae23dda073d52aa54b00577dad084f158c2d934f47be4`.
SHA256 of top100.tsv is
`2694af218401c5595dd5dbdb53bcecfb5d89167207b907d00361f1e1575e687f`.
These hashes cover the text-mode analysis, with no timings or local
paths. The top three are Uniform2754DrawPScale, ModelRows and
Uniform2752FinalPCoreQuotaV2. None is a validated edit.

### Protecting downstream consumers of an isolated change

The local frontier preserves the owner's own references. A module
further up the route might use a declaration that was exported
through this module only. The following second pass handles exactly
that issue for one edited module at a time. It can also find a
deletion-only alternative. It does not grant approval to edit.

For target m, temporarily remove all its outgoing project edges.
Let L(v) be the set of objects lost at consumer v in this experiment.
Set L(m)=C(m) minus m. Visit importers in dependency order. At
a vertex v other than m, take the union of the losses of its imports
then subtract the union of the surviving closures of its imports.
This is exactly L(v), by distributing set difference over the union
of the old closures. Skip vertices with no incoming loss. In a
diamond the two arms may both rely on m. Treating each arm as an
independent bypass for the other would be unsound.

For any replacement header with retained project closure K contained
in C(m) minus m, the true loss at each v is L(v) minus K. Indeed any
old path avoiding m survives. Paths to m are unchanged and every
vertex that reached m can reach all of K. Thus the necessary and
sufficient project demand at m for **all** consumers is the union
of U(v) intersect L(v) over all v including m. Restore the maximal
members of this demand under old reachability to obtain the minimum
project closure for this single edit. Sum sizes of the residual
losses over all affected vertices to estimate the isolated gain if
each is loaded once. This accounts for bypasses, unlike multiplying
the local gain by the number of potential reloads.

For a deletion-only variant start with all direct imports. Try
dropping them in descending closure cost, accepting the deletion
only if the other closures still cover the demand and every inherited
external root. A failed deletion cannot succeed after further
deletions, so the result is inclusion-minimal. There is no claim of
minimum cardinality among subsets of the original header. Neither
isolated variant can be applied in bulk on this evidence alone.

For this calculation add `--review 10000` to each source command
above. This upper limit covers all positive-byte local proposals
in the recorded runs. The optional downstream.tsv reports the
number of consumers losing a needed owner under the original local
proposal and up to five examples. The downstream column is the
replacement header after restoring their demands. The delete column
lists lines to omit in the deletion-only alternative. For either
alternative the suffixes bytes, score, objects, affected and once
give the isolated local reduction, proxy score, affected object names,
number of loads seeing any reduction and source bytes avoided for
one rebuild of every affected module, respectively. The prefix safe
means safe only for the observed graph. It is not a Lean verdict.
These calculations charge the edited module once as well as each
affected importer, while the ranking proxy counts only importers.

The replay exercises a reconverging diamond with and without an
independent bypass. It also checks over 1,000 isolated changes on
150 deterministic 16-node graphs by rebuilding every closure from
scratch, comparing losses, verifying all observed uses and checking
that no remaining proposed edge can be removed individually.

### Downstream results

| Snapshot | Positive local bytes | Lose an observed use downstream | Positive protected score | Positive deletion-only score |
|---|---:|---:|---:|---:|
| Main | 1,282 | 869 | 533 | 106 |
| Signer | 1,571 | 1,080 | 621 | 119 |

Seven signer-side proposals have zero importers, hence 1,564
positive local scores. Combining the two reviewed runs with the
same command as above gives three further 100-row tables.
Use safe_score.tsv for the requested transitive-importer proxy,
safe_once.tsv for the cold sweep with bypasses accounted for
and delete_once.tsv for the constrained cold sweep. SHA256 values
in that order are

* `94872dd48aea350c0d72c586659a185f600d25dabdc73f3d110ca933f6a54753`
* `e6e5015c225226afeaca4d984efc9db94b6fc344d58f4ff964d54c1566167b35`
* `962af8be1d3d2eaa34c2bf6a55accacaa2f2e374373b3407934f89cb337c7b5a`

On the signer side Uniform2754DrawPScale has 983 importers but
only seven loads including its own lose bytes. Its isolated
estimate is 6,426,329 bytes. Uniform2754OrdinaryHistoryOmit
saves 13,807 bytes at each of 3,464 loads, or 47,827,448 bytes.
The strongest isolated deletion-only estimate is 6,384,459 bytes
for Uniform2752FinalPCoreQuotaV2. In each case the actual compiled
object sizes and successful elaboration are still unknown.

### A common plan for an arbitrary subset of approved deletions

Single-edit evidence need not compose. If D uses A via L and R
and both arms can drop A in isolation, doing both can strand D.
Take positive deletion-only groups in descending isolated cold
saving, breaking ties by module name. Test a group against all groups
already accepted by recomputing reachability in dependency order.
Retain it only if every consumer still reaches all its original
required project owners and all original external roots. This yields
a feasible plan by induction. A rejected group can never become
feasible by further deletions, so the plan is maximal among the
tested groups, not necessarily optimal in bytes. It is also valid
for any subset of its individual deletions because restoring old
edges only increases reachability. This last claim does not extend
to substitutions that introduce new edges.

For a final per-object price list, for each consumer take its old
closure minus its closure in the common plan. Count an object once
per such difference containing it. The sum over objects of count
times size equals the sum of bytes avoided over consumers by
interchanging two finite sums. No addition of overlapping isolated
savings is involved. These counts can be repriced independently
using the measured size of each compiled object. Apply this argument
separately on each snapshot. A cross-snapshot shortlist needs to
use the same original header and deletions from both accepted plans.

### Batch substitutions on the integration snapshot

Use the union of both security roots and the signer roots on
`cae8a714ff12afbe5e04d2c7ca754b8be88a2c0f`. Unlike deletion, a
substitution can create a new path that a later change relies on.
Check the complete proposed set each time. Each new edge points
to a strict ancestor in the old graph. Thus the old order is still
topological, and induction gives the exact new closure by adjoining
each vertex to the union of the new closures of its proposed imports.
Reject a tentative edit if any vertex loses a required owner or any
external dependency. Test both unchanged and changed consumers.
This checks the final set only. If an edge has to be restored, adding
it alongside the new edges preserves reachability. Replacing a whole
header with the original warrants running the check again.

On the approved 100 names from `074ebb0e`, the signer inventory
alone flags 76 isolated suggestions for downstream losses. Restoring
owners leaves 56 headers unchanged, two with zero estimated local
saving, and 42 with positive estimated local saving. The owner test
is a lexical screen. It cannot certify that Lean will elaborate.

### Replaying the 38-file batch

Of the 42 positive suggestions, combined reachability rejected
TrioBridgeSwap, PrefixMain and Alias29PinFlexExpand in shortlist
order. For example changing TrioBridgeSwap after TrioWindowMoment
would leave TrioBridgeRate without TrioWindowMoment. A separate
namespace review found that HighStream opens CountCert and could
lose the entire namespace. Leave HighStream unchanged. Use the
two-import deletion-only header for Uniform2752FinalPCoreQuotaV2
to avoid listing 273 owners directly. Recheck all consumers after
these choices. The original branch contains only import changes.

```sh
python3 -I -B docs/reduction/scripts/ImportTrim2752.py \
  --revision cae8a714ff12afbe5e04d2c7ca754b8be88a2c0f \
  --signer-since 9e49e37411e82af919109d37cd6b01186480f8ca \
  --root SignLogCapSubmission2752 --root SignLogCompleteRows2752 \
  --root SecurityClose2752 --root SecurityBands2752 \
  --audit 01cc57c08ddf6bc1249f9d3d9335d12fc0a8e28c --out audit
```

The audit rejects changes outside the route, changes other than
simple import lines, new imports outside the old strict closure,
and losses of observed owners or external roots. It does not check
namespace resolution, elaboration, or proofs. The replay fixture
includes the two-arm conflict from the common plan argument.

The working inventory gave 618 distinct objects and 154,840,448
aggregate bytes for the committed headers. The latter counts the
source size of an object once per consumer losing it. To reprice
the plan, replace source_bytes by the measured original object
size for the same revision, multiply by loads_avoided and sum.
This omits changes in the size of the edited modules themselves.

The Git audit and the replay from cached owner observations yielded
byte-identical prices.tsv files, SHA256
`11734aa9a3682aea345efa657694edfed13cd19d601b86056dd4e5fc5be38847`.
The 38 edits change 5,875 closures. The leading contributions are
Alias29AdaptivePrices (3,492 avoided loads), NetFinish (5,722),
and Uniform2754OrdinaryHistoryPremiumExit (3,466). They account
for 82,352,700 aggregate source bytes together. These figures
assume one rebuild of every route module on the pinned revision.

### Replaying the simultaneous deletion screen

Use the same integration revision, signer base and four roots as
the 38-file audit, with `--review 10000` in place of `--audit TIP`.
The new output joint.tsv records proposed groups in priority order.
Use only accepted_delete for the simultaneous plan. A nonempty
conflict names the first consumer losing an observed dependency
in the chosen topological order. The counters in joint_prices.tsv
are for the entire accepted plan on the unmodified snapshot. They
must not be added to the 38-file audit. Reprice a subset from
scratch if a smaller set of groups is selected.

The self-test compares simultaneous loads for all 150 seeded graphs
to a separate set walk and retries each rejected group on the final
plan. The two-arm fixture in particular accepts the L deletion and
rejects R because D would lose A. The fixture also checks that the
surviving saving for A is exactly one load.

On the 11,564-module integration inventory, 118 of 119 groups
passed together. Uniform2754OutsideTripleFinish would cut a path
needed by SignLogComplete2752. The accepted groups affect 147
objects and save 26,628,412 aggregate source bytes under the stated
model. SHA256 digests for joint.tsv and joint_prices.tsv are
`eafd7409aae19ae5654795e7810c929df7a5065f367156bd1fba49c91aae80fe`
and `356b7adeba873f93ade53cc4813a35e97089bbfa101a446084d484bee4b08fc8`.
