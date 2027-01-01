# Ordered cache agreement (R.13.4.4 integration)

Let rs := orderedRows d f hb. For each usable z in the draw let w be
its runTrial and t the installed member. At each place r, orderedPhysical
asserts two facts.

1. Ordered.observed r (physicalZeros w.sk w.h r) w.h (f.start t r)
   (f.higher t r) = orderedTable d f t r.
2. At each snapshot in this table, the physical and ordinary vectors agree
   on all present ranks and every step.

The attachment and Keeps follow from attachedExpanded and lastKeeps.
For active r take the snapshot from success. Its upper proposition follows
from checkedSome. Every present rank is examined by orderedExamined.
Apply activeObserved and examinedVector. For inactive r use the direct
row's extraRecorded alternative to obtain RecordsLeaf, then inactiveObserved
and inactiveVector. This includes the case of a successful table with
duplicate labels.

Given usable y,z of equal readout base, a place p and hashes equal on
Away p in D, take r ≠ p. The keys coincide by secretAt. The physical
vectors coincide by vectorAway, and the focused oracles coincide as
functions. Indeed the physical zeros coincide by localZeros. A canonical
quarter reads a ring packet at r, as does any low query. These queries are
in the bank and away by ringRowAt. A publicAt r query is in the bank by
Direct and away by publicAway. All remaining answers are zero.

Assume only for active r on the left that f.start agrees on these members
at r and f.higher holds on the right. Call this condition OwnerTransport.
Choose the left snapshot and extract its upper proof. Rewrite the focused
hash, vector, start and upper proposition in the checked computation by
the equalities just proved and propext. Thus both ordinary tables contain
the identical snapshot. By part 2 and vectorAway their vectors agree on
every present rank. Apply lookupAt and observeEq using orderedCovered to
get identical labels and choices for every slot at r. Both successes are
witnessed by the common snapshot. The hidden predicates coincide by
memberHide using message inclusion. This proves orderedAgreement :
OwnerTransport → DirectAgreement (orderedData d f) for this same readout.
Ordering the paid catalog again is definitionally idempotent. For the offer
inputs the remaining transport task is therefore one-sided eligibility
and equality of the ht0 carry across the two ordinary backgrounds.
