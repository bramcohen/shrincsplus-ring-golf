# CERT.3.2.6.C — old discovery square and fixed-slot count

At a join let the old child width be n. Use one flat word
array indexed by Fin T, with left and right slot embeddings
from Fin n. Form the residue tape by reading the word at
each indicated slot and reducing its low 120 bits modulo
the positive join modulus. Salt.left and Salt.right have
length n, and their kth entries are those reductions at
the corresponding slot, since kth entry of List.range n
is k and Salt.row takes its in-range branch. This also
covers width zero, where no entries need checking.

Apply disc_length_eq_cntS with equality of residues as
the match predicate and resMod as both decoders. More
precisely use label120 as the natural-number projection
on the counting side. Two resMod values are equal iff
their underlying naturals agree by Fin.ext, and their
naturals are exactly label120. Consequently the length
of the old alternating discovery list at 2n is exactly
cntS label120 on the two images of the slot embeddings.
Disjointness is unnecessary for this deterministic
equality. It is needed when citing Fixed's probability
bounds, and follows for the two side tags of the rank
array before any permutation.

At a modulus-one join both residues are elements of Fin 1
and the acceptance function is identically true.
stopStep on two length-n lists is 2n. Apply
disc_mod_one_full and use that the length of a take is
at most the original list length to conclude that every
cap at most n squared is supplied deterministically.

These facts give the local step for comparing
FullOldSquares with fixed-position shortage tests. At a
charged node, the shortage complement is precisely the
old cap inequality by the exact count. At a modulus-one
node, that cap inequality follows from shape validity.
Recurse over the old, projected tree. The count uses the
old slot sets even when an enlarged trace would request
additional ranks. The corresponding probabilities still
require the certified dimensions and the distribution
for the projected low words.
