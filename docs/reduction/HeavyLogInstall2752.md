# Installing a prefix budget on an actual history

Fix the code list and enumerate its requested sites and the sinks by
the chronological positions. Keep the realized rows and their name
vectors. At each position w and prefix of length w choose a realizing
row if one exists. Use its complete vector of exit allowances, or zero
for an unrealized prefix. This choice is made once for the entire
vector, before the current name is supplied. Independent maximizing
rows per label would not justify the sum bound.

For each realized row assume that the central and immediate-near
allowances are nonnegative, and are each constant on equal prefixes.
Apply exit_total on that row, using the actual physical destination,
its peak bound and the separate near sum. The selected vector agrees
with the row on every label by prefix equality. Therefore its sum
is bounded by exitCap also at the chosen prefix. The union of refused
labels on equal prefixes is exactly the refused set of this row by
Log.exact_set. Use the resulting size and freshness inequalities and
Ledger.budget at the requested date with the actual deduction. These
supply all fields of Log.Budget and hence a RecordProcess.

For a visit to the current label the extra part of the payment is
the sum of the two row exit allowances and the recent-edge term.
It covers either exit contribution by nonnegativity. For a marker
predecessor, use adjacency on that label's subsequence to identify
the last request. If the physical connection has nonzero delta,
eligibility follows from sending and receiving and the source is a
root. Its entire delta is therefore the recent-edge term. At zero
delta no edge is needed.

The final chronological obligation asserts existence of actual
per-label covers. As these contain data, express their existence
by Nonempty in the propositional statement. The schedule constructor
accepts the resulting witnesses without changing the sum.
