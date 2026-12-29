# Grouping the early-coordinate vectors at 2,752

Represent each nonzero input as a weighted pair (row key,e). Partition
on the row index using the binary sweep, leaving e out of that index.
Within adjacent equal row keys, accumulate a vector by incrementing
entry e by the input weight. Emit one list for each resulting vector.

The [row counts](RetainPackedRows2752.md) at q=12 fall from 1377609
to 457422 across the three widths in the six-stage test. This is an
estimate for distinct keys. Additional collisions of row indices could
only split a key into several adjacent runs, since actual key equality
is tested on every increment.

Let P(a,e) be the continuation price at row a and column e. A vector
of length n(a) has value the sum of V(e) P(a,e) over e below n(a).
Increasing a column adds precisely weight times P(a,e) if e is in
range, zero otherwise. Use that same guarded value for the source
list. Induct on the list one increment at a time. The radix equality
preserves the source value. Thus if the output evaluator agrees with
the vector value on each key, the whole operation preserves value.
No size bound on the sum of two vector entries is needed here.
