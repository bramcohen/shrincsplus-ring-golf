# One paid upper transition at a canonical row

This isolates the transition in PR #682. It relates the actual
search endpoint to the existing paid cylinder at a supplied
representative, tag and carry, then states the row calculation
that will thread carries along the three layers.

## Machine endpoints

For a HandedAt search with target c and handed state v, take
the entry prefix of length k, search prefix of length i and
tree path of length j to v. The inequalities in Entry.pre,
Search.path and HandedAt.tree give k+i+j ≤ allowance l. The
allowance is below CYCLE_LIMIT at each layer. The composition
is a TreePath, so its result equality identifies
(treeRun x.h u l).1 with v. Thus its PC is successPC l and
its readTarget is c by HandedAt.step.

For Search with report result register zero, extend its prefix
using extend_zero, the report's result PC and the zero register.
This yields a further four steps ending at missPC l. Prepend
Entry.pre. By the two search budgets the total is at most
allowance l + 4, which is below CYCLE_LIMIT by cases. Apply
Prefix.finish with the miss endpoint. Hence the treeRun PC is
missPC l, and so differs from successPC l.

## Cylinder consequences

Keep input place p, tag t, carry k and block block for the
paidLayer p l, with the actual entry's address equal to the
representative's address, readTarget of the entry equal to k.val,
TaggedLeaf t from the actual builder, and fullBlock.

In the HandedAt case the machine endpoint lemma gives success
and the exact target. Apply paid_covers to obtain one r,o with
paidHit and matchesBlock. The same witnesses prove that the
successes.select is some o via select_of_success. They also
exclude paidVisit by paid_separate. At a matching finite row i,
the physical target equals (o i).val % newCT (layerNumber l).val
by the last projection of paid_covers and the endpoint equation.

In the zero case the actual launch and entry, agreement, address,
carry, tag and just-proved PC inequality are precisely paidVisit.

## Row reduction

For any Step s and prev a Y = some o, its tag is definitionally
some (a, tau hb l (s.tree a) Y, outCarry … o (s.index a)).
The row is enabled. Expanding UpperRow.W and Step.row reduces
the retained zero test to s.zero at that tag's triple and carry,
on the block of Y. Eliminate the existential in zeros by some
injectivity and the two product projections. Step.next reduces
to the corresponding sel at the same inputs by the option bind.

The row reductions identify inputs and outcomes of one transition.
The layer-specific representatives, successive indices and default
owner carry still need to be threaded through Payment.Chain.
