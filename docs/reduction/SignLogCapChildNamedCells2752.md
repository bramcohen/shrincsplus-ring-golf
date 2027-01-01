# Reading installed answers at owner calls

## Approach

Use the same coordinate for the packet, the installed answer
and the model cell. Check this separately from the arithmetic of
SignLogCapChildNamedPackets2752.md. This concerns execution with
a supplied table of replies.

## Scope

Every atom is a one-block query. Coverage of one-block queries is
therefore enough for this lookup. The first word is different
from 3 and the row is the leaf at the given place, by the field
and row lemmas of SignLogOwnerCell2752. No condition on the
contents of the reply is needed.

## Equality

Fix the header and a table v on its row. For an atom a, let j be
its row coordinate. The query at j is a.query p by construction.
As j is outside the header draw, reading the first component of
the split at the cell of a gives v j by definition. The placement
writes v j at the underlying coordinate in D by Placement.fresh.
Extending this table with an empty cache preserves the answer
because the query belongs to D. Finally the two guard facts above
make the projected function return the same answer. Applying this
argument to each atom supplies NamedCalls.Agrees for the composite
of the first component with Atom.cell.
