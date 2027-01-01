# One paid schedule for a column

Fix the live filter B of HeavyNearSplit, a reference on the stored
cores for every member, the two settings f and a, and a history y.
Filter the finite product of B with the orderings to those pairs that
succeed on y. Summing priorWeight over this filter is definitionally
the column left side after sum_filter. If the filter is empty, the
column follows from nonnegativity.

For a successful pair take the residual trial witnessing compatibility.
Reference.accepted shows, for each block z, that the miss set computed
from y is exactly the set of actual central misses in this trial.
This assertion uses the ranks of that particular trial. Because the
left side depends only on y and the fixed target core, the actual
miss sets agree across all the chosen witnesses. The same witnesses
give the pool, Observed and fibre conditions, the physical path and
the original gate. In particular the gate is available to prove
coverage of the paid misses on each physical trial separately.

Define U_z from the history mask by erasing a(z) if present and
deleting any i with time(z,i)=j. Take the disjoint sum of the U_z
and map by time. This map is injective by division with remainder by
four. Its image U is a finite set of dates below 44, avoiding j. For
each trial, membership at time(z,i) is equivalent to a central miss
there, a(z) different from some i and time(z,i) different from j.

With at least one successful pair, the product of miss rates over U
equals the column price. Indeed the product over the image equals
the dependent product before mapping. Removing the date j is the
same as installing its unit price, so the product over each block
is Reference.pay_eq. The partition before and after j therefore
gives the two ordinary products needed by Donor.contact_column,
with the first root inserted in between. No positivity of a price,
division by a miss rate or independence of the selected witnesses
is used.
