# Query traces of completed lower paths

## Approach

Track the prefix of actual queries alongside the stopped state and step
count. Finish the query accounting at the result PC, where the remaining
ordinary instructions no longer contribute queries.

## Estimate

Every HASH contributes one list entry. The ordinary suffix contributes
zero, regardless of its length. Replay needs inclusion of the selected
list in the representative list, so it is enough to compare queries
through the tree result.

## Proof

For any remaining fuel, the calls on a longer run are the prefix list
followed by the calls from the reached state. This identity composes
by list associativity. For an ordinary suffix ending at a stop, induction
on the ordinary steps gives an empty list even if the interpreter stops
early. Combine this observation with the independently checked first
stop and the remaining fuel bound to identify the endpoint and the
complete list. The stage guard tests only the representative queries.
Trace comparison and the physical tree result itself remain obligations
on the tree implementation.
