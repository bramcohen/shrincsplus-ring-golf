# Installed fresh-price premises (RL-02)

Specialize FreshStagePrice2752 at top = Top.root Top.scanFull sk.
Use Top.root_scanFull_tree for Tree. In the update step require
EntryGap and StepGap only at h with the same live i,j. The only
use of those two hypotheses is hunread_of_gaps under precisely
this live premise supplied to cut_hinv. This includes both implied
directions of the update equivalence.

For Covered it suffices that the footprint of the lifted
SignerLog.sub.run .sign (sk,m) is contained in D. The program
executes the signer image for CYCLE_LIMIT, then returns a pure
result. By Asked.calls_bind, the calls of the execution are a
prefix of the calls of the run. Apply Asked.calls_subset_footprint
at hashOf (m,h) to each such call and use the inclusion. For
certificate_domain this inclusion is the right union summand
at m, since images2752 is the installed submission.

Hence hfresh_installed takes that footprint inclusion, scan
coverage, the two live gaps, live SeedSeen and StageData at
the requested live classes and widths. No separate Tree or
execution coverage evidence is required. Footprint inclusion
alone does not show coverage of an arbitrary scan index.
