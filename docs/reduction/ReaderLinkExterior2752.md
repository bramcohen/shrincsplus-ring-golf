# Exterior table reads, separate from the empty suffix event

The installed Direct gate keeps every tree packet off its suffix.
This note counts a different experiment. Fix a finite set F of
unprescribed tree addresses and a fixed Records object R. Let x be
uniform on tables F → BitVec 256. Suppose the observed first reads
at N times are described by A(x,i) in Option Query, with values in
F, no repeats and the following one-sided stability condition.

If y agrees with x at the addresses A(x,j) for j < i, then
A(y,i) = A(x,i). This is a trace property of the experiment.
It must be checked before applying the result to a concrete run.

For every tape d and cut m ≤ N there exists a table x such that
x(q) = d(j) whenever j < m and A(x,j) = some q. At zero use
the zero table. To advance from m, keep x if A(x,m) is absent,
and otherwise update that one cell to d(m). The address is new.
Thus the two tables agree at every earlier request, and stability
preserves all addresses through m, including the updated request.

Choose one full compatible table X(d) and set K(d,i) = A(X(d),i).
For any two compatible tables with tapes agreeing strictly before
i, their addresses at i coincide by strong induction. Indeed each
earlier address coincides by induction and the two table words at
that address are the equal tape entries. Thus K is Adaptive.

For any initial table T, dest K T d is compatible with the same
trace. At each i use stability from X(d) to dest K T d. At earlier
addresses both tables equal d by compatibility and dest_at.
Therefore every read of the destination at i has exactly address
K(d,i) and answer d(i). The proof uses no independence of X(d).

For a table x let B(x) be Records.Exception for the read relation
A(x,i) = some q and x(q) = a. Then B(dest K T d) implies schedule
inversion by Records.exception_cover. For each T bound its sum
over d by tape_linked_sum applied to Schedule.path. Sum over T and
use Coupled.sum_transfer for the table and the auxiliary tape.
The other side is card(Tp N) times the sum of B over uniform x.
Cancel the positive tape cardinality, giving at most
card(table) times 6 N floorQ² for N ≤ 2^127.

The auxiliary tape is summed out. It is not the installed service
suffix. The uniform exterior table law and stability of the physical
run are distinct remaining obligations.
