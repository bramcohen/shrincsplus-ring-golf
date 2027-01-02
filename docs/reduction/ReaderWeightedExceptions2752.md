# A weighted exception set for the installed grid

## Approach and estimate

Reduce the budget question from #671 to a finite allocation with
exceptions. The estimate is one Lean module. No hypothesis on
the cardinality of the history type is required.

## Worked argument

The exact numerical budget from ReaderWeightedRowSeven2752 is
6 times (Q minus 6) times the number of carriers. Give each copy
its launchWeight, the cardinality over all candidate preimages.
Delete a set of copies of total weight at most the budget. For
each remaining positive-weight copy without terminal signal,
require one eligible pair at its own tag. At each visible key
the number of distinct assigned answers must be at most 2^256
times physicalCap 7. All these constants are definition values.

Necessity follows by deleting exactly the missed copies of the
chosen optimal family. Their weight is its miss count by the
weighted grid identity. Each remaining nonsignalling copy is
covered by an eligible answer, so allocation_iff applies.

For sufficiency take the union of assigned answers per key using
allocation_iff. A copy outside the deleted set with positive
weight has either terminal signal or a retained eligible pair.
All other copies outside the deleted set contribute zero. On
the deleted set every miss costs at most its launch weight.
Summing gives the desired bound for this family, hence also for
the optimum. This reasoning never deletes an empty clause of
positive weight for free. Finding an allocation after a deletion
within the budget remains a gap.
