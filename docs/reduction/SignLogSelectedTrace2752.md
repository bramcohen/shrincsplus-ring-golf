# Selected trace from the prefix at the caller

## Approach

Stop the selected and representative executions for comparison as soon
as they have issued the relevant queries. Only the selected prefix must
reach the successful return to the caller.

## Estimate

Both prefixes must fit the interpreter fuel. The selected dispatch and
descent add no queries, even if the remaining fuel is short. The
representative suffix can contain additional queries.

## Proof

Write the representative fuel as the remaining fuel plus the prefix
length. The trace prefix equation expresses the complete list as an
append, so membership in the initial list implies membership in the
complete trace. For the selected run the ordinary path to reveal proves
that the prefix list is already the complete list. Transfer membership
using inclusion between the prefix lists.
