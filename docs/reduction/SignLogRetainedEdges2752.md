# Recovering the selected path from local creation records

Fix a retained visit r and a verifier group g. Use the ascending
memory values b(m) = r.physical g m from SignLogRetainedSlots.
Write J for start, W for width and N for repeats. The first four
groups have W=N+1, the last has W=N. Let R(m) be the selected node
at local height m, d the initial direction, and P(m) the two children
ordered by the low bit of d shifted right m, using R(m) and b(m).

The local creation evidence has two parts.

1. At each m<W the matched labels, after reduction modulo 2^120,
   agree modulo the slot modulus at J+m.
2. At each m<N the stored parent R(m+1) is the decoded answer for
   the creation packet with children P(m). For the owner use kind
   6, the owner location, parent number (d shifted by m)/2, height
   m and step zero. For a hypertree use PathFold.words with tree
   kind and address, direction d shifted by m and height H+m.
   The initial direction is the leaf index shifted once and the
   initial height H is shallow+1. The first parent R(0) is external
   to these records. Its children are the tip and first label for
   a hypertree, or the terminal row pair for the owner.

Prove a suffix statement with m+n=N, index value J+m, node R(m)
and direction d shifted by m. At n=0 the endpoint is R(N) even
if the Fin 36 successor wraps. Accordingly require the index
equation only when n is positive. Otherwise Retained.slotValue
identifies the sibling, hence the label and ordered pair agree
with Label and pairAt. Rewrite the creation equation and apply
the induction hypothesis to m+1,n-1. One more shift equals
a shift by m+1 by successive division by powers of two. For
n>1, J+m+1 < 36 by room, so the next index equation is exact.
The owner start is zero, hence the j.val packet argument is m.

This yields Owner and Fold. In each of the first four groups,
apply the same read once more at N to get the last Label and the
ordered pair without hashing it. The last group stops before
reading slot 36. The local creation evidence is an input to this
lemma and must be obtained from the selected records.
