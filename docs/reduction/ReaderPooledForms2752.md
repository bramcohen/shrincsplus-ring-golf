# W19.78 Recover the three Alias29Pooled banks from the row inequalities

At cae8a714ff use the nine rows of AllRows with their integer
scales a from the compatible proof. For k from zero through two
emit a leading zero and 98 entries. Define

    D(a,j) = a · (if j ≤ 28 then 1000 else a)
    M(k,j) = max over rows (w,a) of
      ceil(upper w k j · 2^40 · 1000000 / D(a,j)).

Here upper is the existing maximum of the two endPt values in
Alias29Mass, including their individual ceiling operations. For
j from 1 through 28 round M upwards to a multiple of 2^80. For
j from 29 through 98 use M itself. Keep the default empty list.

Indeed D is positive for every supplied scale. The condition at
i = j−1 in conforms for a candidate x is exactly that x is at
least the displayed ceiling for each row, by integer division.
Their maximum therefore gives the least simultaneous bound.
Among multiples of 2^80 the least bound is 2^80·ceil(M/2^80).
The lattice restriction reproduces the stored numbers. It does
not follow from conforms alone. In particular the first k = 0,
j = 1 entry exceeds M by 483985365544107820187648. Replacing it by
the unconstrained maximum would change the table.

Generate the literal lists with a local elaboration helper using
the cap and values constants and the given integer scales. The
helper can evaluate natural arithmetic directly without executing
the noncomputable rational row definitions. Leave compatible and
all its kernel decisions unchanged so the original row hypotheses
and inequalities remain checked.

Run python3 -I -B docs/reduction/scripts/ReaderPooledForms2752.py.
The pilot uses Short2755's N and deep values at 1 and 3, Windows93's
Zm, the three ticket counts and the Alias29Weights entries. All
three 99-entry branches are reproduced byte for byte with SHA256
93d26929384b26e9783faf6d36590e99a2ec20bee973eee4038e2929e0a064bc.
Of 12489 B reserve 6489 B for the generator, constants, names and
formatting. Model −6000 B and +3 CPU s of elaboration allowing
about 0.57 ms per endpoint, 0 μG. Take credit only if Alias29Pooled
survives the load route. No projection chains or other proofs are
counted. Check combined bytes, generation, comparator time, memory
and printed axioms before adoption.
