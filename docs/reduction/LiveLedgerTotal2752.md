# RL-04. Live cases suffice for the unrounded total

Work in InteriorFold.Joint.History with the existing exactRows.

```lean
theorem liveExactTotal {f : Kernel} (checks : LiveChecks f)
    (price : 257 * exactSum f ≤ 572283269120) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843

theorem certificate_joint_of_ledger (tests : LedgerTests jointLedgers)
    (pairs : PairBound fastJointKernel cs75) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843
```

The indicator of the physical event at load q is at most the sum of
caseMass over selected cases, by caseCover on the event and casePositive
off it. Commute the two finite averages with that finite sum. Now consider
a single case. If it has a nonzero entry, take its varyingSource witness
from LiveChecks. Bound the average of caseMass by its average scheduled
mass via caseBound and then by handoff times kernelCost via SourceCheck.bound.
If it has no such entry, the average is zero and the same inequality follows
from nonnegativity. These are comparisons of the individual averages to
numbers. The initial cover uses caseMass, which has no dependence on the
chosen witness. Thus no two menu functions have to be equal on any fiber.

Sum and use pairCost, then multiply by nonnegative W. This gives exactly
handoff times exactPair as in menuPair. Substitute that estimate into
joint_of_rows with spill_ceil and exactTotal price. The resulting bound
is the one in varyingJoint. In particular the estimate uses neither a
per-load comparison with bookKernel nor a source on an empty case.

For the second statement, use exactSum_le_of_pairBound on pairs.
Use fastJointKernel_eq to identify the kernel of liveOfFixed applied to
fixedOfLedgers tests. This suffices for the first statement.

For images2752_certificate_of_ledger take the hypotheses of
images2752_certificate_of_live, replacing CertificateSources by
LedgerTests jointLedgers. Derive termination from the same owner offer.
Take the tree subset of certificate_domain by left inclusion and signing
subsets by sign_subset_certificate. Thus sign_price_of_live_estimates
supplies the price premise of certificate_of_final_rows. Use the second
statement for its joint bound and retain the reader and owner walk.

This proves an alternative sufficient condition for the target bound.
It does not construct the common physicalSource required by integrated.
The concrete live ledger tests, pair ceilings and other certificate inputs
must still be supplied.
