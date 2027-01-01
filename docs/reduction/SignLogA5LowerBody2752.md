# Instantiating the counted lower body

Use the integration theorem entryProduct with the same launch and
the exact entry produced by entryOfIncoming. This fixes its state,
target and history hash. Apply lowerBodyFromReport to that entry and
product. Thus at each incoming x d w l y u one obtains

    finished x.h (stop l) (addr (judgeIndex l) x.p)
      (start x.v (baseAt x.p l) y l) ∧
    Compare x.h x.v u l y (baseAt x.p l) (chosenAt x.p l)
      (nextReady x d w l) (allowance l) ∧
    HasCounts (treeRun x.h u l).1 ∧ TopBank (treeRun x.h u l).1.

Project the first three conjuncts for the original lowerBodyGoal.
Keep the fourth for failure reentry. For the projected retry row
use entryReports with the alternate hash at that same entry. Neither
projection changes the oracle on the incoming prefix. The proof
uses the bank and record producers in SignLogLowerReturnDone2752
and requires no extra choice of physical witnesses by the caller.
