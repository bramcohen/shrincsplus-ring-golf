# Keep the paired bound without the older receipt window

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| MR | paper, medium | astra-w20 | WalkUnion2752.py after WU, M1 lines 64–74 | 0 | −8000 | −15.82 gross plus two unknown |

In Uniform2752LocalFourM1 at 339386afd retain LocalFourNatural.
Replace the PhysicalFour import with the following.

```lean
import Uniform2752LedgerCore
import Uniform2754PairedLowComplete
import Uniform2754ChainPhysicalInvoiceSplit
import Uniform2754OrdinaryHistoryProbePickGuide
import Uniform2754FinalLoads21
```

In the existing Physical namespace move charge_rescale and
paired_candidate from Uniform2752M1 before deep_le with their
original statements. Report both axiom lists. Unfold both charge
functions. With S.scale = 5713/4002 and Uniform2754.scale =
4379/4002 the identity follows by multiplication. The ratio
5713/4379 is positive, so multiplying primaryLowClosed by it
gives exactly the paired estimate. All three uses in LocalFourM1,
LocalFourHM1Caps and LocalFourHM1Fold can therefore stay unchanged.

ChainPhysicalInvoiceSplit supplies exactRows and exactValid and
imports the lowBill inequality. FinalLoads21 supplies retained_exact
for retain_natural. Preserve all three imports formerly obtained
from Receipt. No use of the separate screened window is required.

Reproduce by setting dependencies of Uniform2752LocalFourM1 in
WalkUnion2752.py close to those six modules and comparing the
three-root closure after --tickets --small --uniform. The five
removed modules have prefix Uniform2752 and suffix M1, PhysicalFour,
Receipt, ScreenedCore and WindowBudget. SHA256 of sorted lines
is `53e2fcc22dddc9b19d8e5593e723a3e48f712103442c760c33f5cd7d127359a0`.
The 42-module downstream screen including LocalFourM1 finds
only paired_candidate among simple theorem, structure, definition
and abbreviation names. Check dotted names, instances, namespace
opens and the actual signer and supplier roots in integration.
For example a separate ReceiptSum imports M1. Do not remove
that import from any unexamined root.

The five ledger files are 28238 B. SourceStructure2752.classify
excludes 12253 comment B and all setup and scope before charging
the copied proofs, new edges and spacing reserve. Keep just 8000 B
credit. Three known historical rows contribute 15.82 CPU s above
launch cost, two are untimed and no whole launch disappears.
Reprice after queue validation.
