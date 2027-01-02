# Reverse containment for a paid caller

Fix a physical Entry with its Launch, address, target and tagged
builder, and a successful paidHit matching the physical table on
its occupied support. Then every query q with row2752 q different
from none in the stopped tree execution from the caller is at an
occupied cell of that paidHit. The query list here starts at the
caller, after the incoming carry, and stops at the layer stop.
There is no assumption that the two search traces are identical.

First, a Builder from the caller has only queries with no row.
Compare it with buildOne at the same request. Both TracePrefix
lists have length All.blocks, so LowerLeaf.traceLength identifies
them. The latter also has the inner trace starting at the lower
leaf base. Apply installedQueries to that trace against itself.
This gives permitted at every address. If a query had a row, use
top 0 and top 1 to obtain a contradiction.

Second, while constructing paid_record_with_trace, keep the builder
trace bs, the empty setup trace and the search trace qs. In the
success branch their composition ends at the result PC with the
success register set. The same budget as for the path cut bounds
their total by CYCLE_LIMIT. Apply through_result to the composed
trace and the selected inputs. The caller list is bs ++ qs.
Every row-addressed member belongs to qs. The paid cell coverage
and seenMap conditional give an occupied coordinate with the
physical answer.

Finally paidHit.entry_success_of_match supplies success for any
matching paidHit. Reconstruct the physical paid record by the
strengthened theorem. Both match the physical table, so paid_common
identifies their partial maps. Thus even a different successful
witness for the same tag and agreement on just its occupied
queries suffices. In particular every first or repeat leaf packet
from such a caller at a valid HT2 or HT1 tree has a row by treeAddr.
AtomStep then supplies its exact slot or predecessor. This does
not include arbitrary machine queries outside the caller segment.
