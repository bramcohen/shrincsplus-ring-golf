# Remaining private inputs to the late core

At 91899752aa59aa935e05f2831d963f7077d2c7ba, follow module headers
from Uniform2752LateFormulaCore, using the queue's extra source files
only when the revision lacks the module. Deduplicate by module and
sum file sizes. This is an import estimate before declaration pruning.
The root assumes FormulaRows. It does not certify completed delivery.

| Family | Files | Bytes | Status |
|---|---:|---:|---|
| ChainCompactStore including Root | 11 | 11594716 | Product port, old path still present |
| Alias29End | 173 | 3871097 | Outside frozen S, investigate terminal books |
| ChainCompactRows | 6 | 2423672 | Product port, old path still present |
| ChainLateProofH | 7 | 2205165 | Outside S, profile certificates |
| ChainPrefixProof | 28 | 1258538 | Outside S, direct low loads |
| HighSourceRolling | 3 | 444946 | Shared with LowBalance and in S |
| Late | 123 | 416494 | Includes weighted terminal and exact prefix |
| ChainScalar | 4 | 149078 | Separate callers |
| HighSourceOrbit | 6 | 132811 | Prices 4171 shared with LowBalance and in S |
| ChainRepair | 4 | 121169 | Catalogue and layout |
| ChainOrdered | 19 | 114325 | Includes native extra wrappers |
| ChainDetailed | 2 | 108489 | Only through SmallPanelComplete |
| Uniform2753Sides | 28 | 66846 | Reproducible from LateIncompleteCensus |
| Other | 5 | 40076 | ChainLateProofTicks 7567 in S |
| Total | 419 | 22947422 | No RateData, RateFixed or RateCells |

The intersection with the frozen S import graph is precisely the
three Rolling files, OrbitPrices and ChainLateProofTicks. The Product
replacement is a change of supplier, not a same-name substitution.
[SPorts2752](SPorts2752.md) assigns the 99-file Product group to
the scalar store from 6263f64d0 and describes trial 06edbfa74.
Its 14017676 layout bytes differ from the 14018388 raw bytes here.
Do not deduct those bytes until the callers actually change.

## Where to cut

* The InvoiceFit import of SmallPanelComplete alone accounts for
  both Compact families and ChainDetailed. Omitting that edge in the
  reach analysis leaves 8820545 private bytes. Removing only
  ChainSupportAll saves none, since ChainDetailedFinish and
  SmallRowShape still reach both stores. InvoiceFit.fit actually
  calls Small.Panel.allPagesFit. Split off the prices and Inputs
  from the fit proofs before cutting. The three callers are Batched,
  Factored and Mixed under ChainPhysicalInvoice. The core uses the
  prices and the numerical late comparison. This is a proposed cut,
  with no claim that deleting the import alone compiles.
* Alias29EndBundle alone is 3195231 bytes, followed by EndWide
  337315, EndTails 214644, EndResult 110175 and EndTools 13732.
  Removing ChainOrderedProofNativeExtended alone leaves a path through
  ChainOrderedProofNativeMoments and EndFull. A common replacement
  has to supply the checked EndRoot lookups or remove both consumers.
* ChainLateProofH9 is 1270224 bytes, H8 is 581712 and H7 is 242900.
  ChainLateProofMoment uses ChainLateProofProfiles. A smaller producer
  must recover the checked shape bounds for the profile counts.
* The prefix family includes 378482 bytes of DeckB, 309015 Trace and
  264911 LeanOnly. The 12 direct suppliers still need these. The
  formula for incomplete rates does not imply their separate totals.

The raw private totals for the old and new named late wrappers are
881504582 and 384216686. Their difference is exactly 497287896.
The smaller core removes unrelated reach for isolated checks. The
same bytes may already be required elsewhere by an integrated build.
