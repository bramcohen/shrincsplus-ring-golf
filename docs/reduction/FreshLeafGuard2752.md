# Guard the lower leaf builder instruction by instruction

Let the guard be any predicate on the installed machine state that
is false at every state whose PC is in the leaf or helper window.
Use the same zero-link execution that supplies the lower leaf
builder's exact trace and group cuts.

At every successful fetch in the zero-link execution, the leaf
invariant puts the source state inside the window. The relink
operation at that source changes x1 alone, so the new PC still
excludes the guard. For an ordinary instruction, apply the existing
relinking lemma to the one-step path. Its tail has length zero,
so the relinked fetch and ordinary transition supply a one-step
stopped prefix. The invariant at the destination allows induction
over the remaining ordinary path. For a hash instruction, use
the relinked fetch, mode, and validity from the hash simulation.
Its input is the original query, and its write is the relink
of the original destination. This gives a one-step stopped
prefix and the destination invariant. Induct over the exact
trace and concatenate prefixes at each join.

The exclusion only covers the sources of executed instructions.
In particular, the original return to PC zero is relinked to the
caller, where the guard may hold. Expose the original exact path
from the leaf builder along with its existing trace, costs and
group cuts so the guard applies to the very same run.

The half-open intervals for HT2, HT1 and HT0 respectively are
[0x5420, 0x5808), [0x491c, 0x4d18), and [0x3e08, 0x41ec).
The high endpoint is the tail PC plus 284. The abort PC 0x1238
and the corresponding stage handoff PCs 0x41ec, 0x3748, and
0x69cc lie outside. This establishes the guard for the leaf
builder. The caller launch, search body, and final report still
need their own guard evidence.
