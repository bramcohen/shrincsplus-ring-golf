# Certificate imports and the low-row bridge

RS-04c and RS-04k use the conditional root `Uniform2752CertificateReduced`
at `80971278e9cb342857b67df09417fe06ece6ba2d` on `g6m42/cert-asm`.
The consumer `Uniform2752CertificateLow` is unchanged through
`8b4dd77801c5ce708134fe58e8e5cbf1f2eb2a93` by byte comparison.
Neither consumer belongs to main at `00480a64b8ae93e2904724e59be07460c92917a9`.

All file counts and byte figures below are measured. For closure counts I used
`tools/build.py`'s `header_imports`, following local modules from the root
once each, then repeated the walk with the specified edges replaced. Raw
bytes are UTF-8 file lengths including imports. No missing generated source
is assigned a size. No packed-size credit is claimed.

## RS-04c

Deleting the import of `Uniform2752InteriorPairBridge2752` would disconnect
1,751,649 raw bytes. That deletion breaks the statement and proof.
`CertificateSources` fixes `fastJointKernel`, `CertificatePairs` fixes that
same kernel and `cs75`, and `certificate_joint` applies `integrated` with
`exactSum_le_of_pairBound`. Replacing the kernel with an arbitrary function
would change the remaining certificate obligations.

In `Uniform2752InteriorJointLedgerBuild`, `bookProfiles` uses the exact
`rankToken` from `Uniform2752InteriorJointRankAtoms`. The path via
`jointLedgers.ops`, `buildMatIn` and `bookProfiles` is live even if all later
weight declarations are dropped. The first-dispatch import is different.
The full source still uses `Ledger` and `Dated.ageNum` in `rawJointWeight`.
Replacing just the first import with

```lean
import Uniform2752InteriorJointAgeCharge
import Uniform2752InteriorJointLedger
```

removes four modules (`FirstDispatch`, `EndpointOffer`, `AgeSupport`,
`OfferCarry`, all prefixed by `Uniform2752InteriorJoint`) and nets 12,902
raw bytes after paying for the new imports. This is a candidate for the
conditional root only. Restore the direct import in any new supplier that
actually constructs `FirstWitness` or uses `firstDispatch`.

I inspected the R4 output of `tools/pack2752.py` at
`5ef31bf9c4b56a5598ab2373234d40d6418045c5` with the RS-04 import cuts
from `a0e6257ac066421db4bca15cf8e6143cf090f23b` overlaid.
Of those four modules, only `FirstDispatch` survived, with 1,618 bytes
and a `FirstWitness` structure. R4 had already dropped the age and offer
proofs. A link to this structure in the final supplier would remove the
reason to split this edge. Keep it while the supplier is being assembled.

## RS-04k

`SourceLowBridge2752` selects `naturalDeck` from `Walk2752`, although
`Uniform2754ChainRadiusProofJointShiftDeck` defines it in `Radius`.
The conclusion already uses `Radius.naturalDeck`. The unqualified
`source_walk` in the proof is in `Radius.Reuse.Later.Walk2752`.
Commit `66e7dac3de41ea54a1b2564d8beb8f1c5c129404` on `g6r7/low-bridge`
matches the two opens in `SourceTargets2752.retain_of_numerators`.
Probe `SourceLowBridge2752` on the bundle before integration.

The following candidate leaves the two public certificate statements
unchanged. `SourceLowLoad06_2752` imports `SourceLowLoadT05_2752`,
which imports `SourceFinalCheck2752`. Its `final_sound` still supplies both
numerator proofs. The first case covers indices below ten, the second
covers ten through nineteen and the last covers the rest of `Fin 28`.
The direct term uses the first projection and transitivity. The terminal
term uses the second projection for the same checked rows. No new
inequality or numerical check is assumed.

Measured raw lengths for the corrected bridge and its consumer are
1,348 + 2,059 = 3,407 bytes. Applying the following diff gives 2,323
bytes for the reachable consumer, saving 1,084. The separate bridge file
can stay in the repository. Using `MinSyntaxR1.collect_rename_map` with
empty frozen sets on just these files and running `minify_source` with
delimiter tightening gives 2,547 and 1,724 bytes respectively. This
isolated test omits global renaming and grouping. Probe
`Uniform2752CertificateLow` and `Uniform2752CertificateReduced` and compare
the full venue outputs before adopting the inline variant.

```diff
--- a/src/Uniform2752CertificateLow.lean
+++ b/src/Uniform2752CertificateLow.lean
@@ -2 +1,0 @@
-import SourceLowBridge2752
@@ -12,2 +11,2 @@
-  apply finalCertificate_of_rows
-  intro t
+  rw [finalCertificate, List.all_eq_true]
+  intro t _
@@ -28,0 +28,2 @@
+open Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752
+open Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
@@ -45,2 +46,3 @@
-  images2752_certificate price reader (low_rows_of_final certificate_final_rows)
-    (low_terminal_of_final certificate_final_rows) joint walk
+  let h := final_sound certificate_final_rows
+  images2752_certificate price reader (fun t ht => (h.1 t ht).trans (direct_budget t))
+    (source_walk (FixedUnit.receipts firstLimit h.2 (fun t _ => first_budget t))) joint walk
```
