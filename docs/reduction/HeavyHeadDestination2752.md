# Supplying the two destination tests from the target path

Choose the view at j with the sibling as origin, reflected exactly
when the continuing child is left. The continuing child then has
oriented coordinate one.

For an ordinary head at offset ten, physical reception gives a
placed site at depth d≤9 from a root a with a+d=j+10. Starting at
j+1, follow the target path 9−d steps to a. Convert placement to
the signed Alternate interval and apply Columns.dest_bound. This
gives residue at least 1536 with no early-slot hypothesis.

For a guard at offset nine, follow the target eight steps after
the continuing child. By transfer, its oriented residue lies in
[256,511]. The physical guard differs by z in [512,1537] modulo
2049. Reflection replaces this by 2049−z, still in that interval.
The sum is between 768 and 2048, so its residue equals the actual
sum, including both boundary values. This gives the existential
decomposition required by Guard.Destination.

Use as edge the physical connection delta for sources with a root,
and zero for sinks. Sinks never supply an outgoing root edge.
Physical sending and receiving give the excess bound for every
root source. Together these facts remove the free destination
and edge comparisons of Bundle.heads. The contribution paid to
each destination is the sum of the two parts divided by 2048,
which recovers Ledger.first on multiplication by 2048.
