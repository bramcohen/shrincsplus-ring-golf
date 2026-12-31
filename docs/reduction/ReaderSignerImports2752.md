# Narrow two imports shared by the signer and the chain

H at e4d24fb1c, signer sources at 0c6a473ce, Mathlib at
0df444a360eaa60ab8c11dca51a86af692955474. This is a source scan
and a proposed pilot. No import change is certified by this note.

## Reach and cost

Take the transitive closure of local import lines at the signer
revision for each H module. The only local ancestors with a literal
import Mathlib seen in the two samples are Alias29PortProb and
Expand. They occur as follows.

| Sample | Neither | PortProb only | Both | CPU s | System s |
|---|---:|---:|---:|---:|---:|
| 7.2 Cap and Owner | 12 | 90 | 84 | 1966.22 | 1223.47 |
| 7.1 A5, HT3, Heap, Lower and Upper | 12 | 41 | 0 | 570.13 | 319.57 |

Among the 215 affected files, system time sums to 1424.24 s and
has median 6.13 s. The other 24 have median 3.70 s. This difference
is confounded by source, machine load and other ancestors. In 7.2
alone the twelve unaffected files have median 7.19 s. Do not infer
a positive causal saving from these comparisons.

## Proposed import sets

For Expand use Mathlib.Algebra.BigOperators.Ring.Finset and
Mathlib.Algebra.Field.Rat. The first supplies the product expansion
over subsets, prod_neg and Fintype.prod_sum used in compress. Keep
the statement and proof identical. Check GuardMoments and
RootPrefixKernel immediately after this change.

For Alias29PortProb try Mathlib.Algebra.Order.BigOperators.Expect,
Mathlib.Data.Real.Basic, Mathlib.Data.Fintype.BigOperators and
Mathlib.Tactic.NormNum. These cover the principal ordered average,
real, finite product and numeric obligations. In particular
Algebra.BigOperators.Expect contains expect_product, expect_comm,
expect_div and the finite sum conversion. The fiberwise sum
lemmas come through Group.Finset.Basic. Check all five immediate
consumers at the signer revision, namely Alias29PortNode,
Uniform2752DigestCensus, Uniform2752PhysVisit, Uniform2754CallsBind
and Uniform2754CallsRows. Restore any missing import at the first
actual consumer. In particular check tactic and instance availability
in later modules that previously inherited Mathlib incidentally.

For scale I counted 8311 Mathlib import lines in Mathlib.lean.
Starting at the direct named Mathlib submodules of the local
ancestors, substituting these two lists, then following explicit
Mathlib source imports gives a median of 2840 distinct Mathlib
names in the 174 affected 7.2 files and 2733 in the 41 affected
7.1 files. This approximation ignores imports via other packages
and generated commands. It describes no actual process memory.

## Allocation beyond the signer

Use graph.tsv alongside the ResourceLedger S manifest, and the
ce555759e exclusions for Product, suppliers and 81 Verifier files.
Also exclude the load group. Of 7478 remaining names, 4555 have
a known umbrella ancestor at one or both proposed roots and no
other known local umbrella ancestor. Here known means direct
import lines from cae8a714ff on the redirected graph. Require
each node of a candidate's closure to have a scanned import list
at that revision. This conservative screen leaves 2448 candidates,
2416 of them depending on Expand alone. The stricter sample includes
only nine measured names. In particular the 579 potential Chain
beneficiaries fall to 42 under the stricter screen. Check the
redirected source blobs before using the larger estimate.

## Trade flags

Use NonceRestGate2752's 5.76 CPU seconds per launch. Assume that
a quarter of that component can be avoided where the entire bundle
loses the umbrella. The body cost per file remains unchanged.
For a bundle with even one remaining umbrella dependency count
zero. Count a useful bundle only once across all families.

| Alternative | Direction | Δ μG | Δ CPU s | Δ source B | Risk |
|---|---|---:|---:|---:|---|
| 215 signer observations in 18 affected bundles | spend | 0 | −25.92 | +4096 | high |
| 2448 S candidates in 204 affected bundles | spend | 0 | −293.76 | +4096 | high |

These are alternative scenarios at twelve files per bundle, each
including a reserve for downstream imports. Launch counts in the
actual manifest and the number losing the umbrella must replace
those assumptions. Use −1.44 s per successful affected launch.
Do not subtract again from the 4.46 s body proxy for an untimed
file. An existing estimate that already discounts an umbrella
import on the same launch takes priority. With separate processes
for the 215 signer observations the corresponding sensitivity
would be 309.60 s. That figure is incompatible with the twelve-file
model. Measure compilation and replay on a pilot before assigning
any credit. There is no change to the probability or trace proof.
