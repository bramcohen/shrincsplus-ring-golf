# Atoms of the measured physical table

Fix a measured fine index (i) and an observed finite domain (D).
The book table uses its prescribed outside value (o_i) and a uniform
assignment on its free set (N_i). A prescribed comparison table
(y:D\to\mathrm{Ans}) is possible exactly when
[
 o_i(q)=y(q)\qquad(q\in D\setminus N_i).
]
For a free coordinate in (D), the unique required value is (y(q)).
Free coordinates outside (D) are unrestricted. Partition the free
coordinates into (F_i=N_i\cap D) and (U_i=N_i\setminus D).
The compatible free assignments are in bijection with arbitrary word
functions on (U_i), by restriction and by filling the other
coordinates from (y). Every word function on (N_i) is equivalently
a pair of word functions on (F_i,U_i). Therefore the conditional
probability of the physical table (y) is zero when the outside values
disagree, and otherwise is
[
 1/|\mathrm{Ans}^{F_i}|.
]
No assumption that the free set is contained in (D) is needed.
For instance a free coordinate outside (D) cannot lower the
probability of any observed table.

The book leaf above (i) has two uniform factors, a free assignment
and a suffix tape, with total weight (mathrm{price}(i)). If the test
ignores the tape, sum it out. Multiplying the preceding probability by
(mathrm{price}(i)) and summing over the fine indices selected by the
column, signing coins and usable predicate gives the exact measured
live demand for each target table atom. This is the weighted counterpart
of the installed cylinder count. If one tape is also prescribed, its
additional factor is the reciprocal tape cardinality. The same atom
law holds after the suffix exchange for tests of the table and fine
index alone, by `Book.invariant`. Including a tape observable in that
last step would require a joint exchange law.

This computes the measured side of a physical capacity comparison.
The remaining inequality is that its compatible outside prescriptions
demand no more than the installed source supplies, at every joint
coin-and-table atom. The base source law by itself does not imply
that inequality because the actual forced outside values need not be
the values of an unconditioned ordinary table.
