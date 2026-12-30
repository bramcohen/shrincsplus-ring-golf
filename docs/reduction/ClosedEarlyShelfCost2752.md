# Read the five early shelf columns without recomputing the grid

Preserve the full grid_shelf statement in
Uniform2754RimArithmeticEndIntervalGrid34Closed2752, including the
two reversed keys. Project the first coordinates of rows. The resulting
list is definitionally [(0,0),(0,1),(0,3),(1,0),(3,0)], since the
projection ignores all the weights.

For any function f, read position j ≤ n from the list obtained by
mapping f over range (n+1). Its length is n+1, so optional indexing
returns some (f j) and the default is unused. This suffices directly
at the first three keys. For the last two, Cap.lookup uses only the
minimum and maximum of the coordinates. Commutativity gives identical
moment functions at a cut and its reversal. Projecting, packing and
reading these identical functions gives identical columns. Thus the
last two keys read the appropriate ascending pages as well.

The proof reduces the five key projections and applies the list identity
to symbolic j. It avoids 5 × 35 closed comparisons of packed shelf values
and does not change the contents of the pages or any downstream check.
