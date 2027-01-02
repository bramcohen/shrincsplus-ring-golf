# Treat each mask index as a digit position (6.2.2.13)

Use Atom a second time with constant mask zero. In this application
degree is the mask index, not the number of surviving tokens. Define

    lanes z = z.zipIdx.map (fun p => (0,p.2,p.1))
    encode s xs = mass (emit (2^s) xs) 0 0
    coeffAt xs i = mass (counts i xs) 0 0.

The exact pair output by the last two folds of Core.masks on a
list z of rounded integers is

    (encode K.field (lanes z), weight (lanes z)).

Induct on the zipped list with arbitrary initial word. Each shift
is multiplication by 2^(s*i), exactly (2^s)^i. For the second fold
use additivity and projection of the first coordinate of zipIdx.
The digit coeffAt (lanes z) i is z.getD i 0. Induct on z with
zipIdx starting at any k and address k+i. When i=0 the suffix
cannot contribute because all its indices exceed k. For i+1 the
head contributes zero and the new address is (k+1)+i.

Appending observation lists adds encode, weight and coeffAt.
Multiplying all weights by a multiplies each of those quantities
by a. These are list identities with no bounds. Finally whenever
weight xs < 2^s, readMass with d=i=0 (selector arguments) recovers
coeffAt xs j by a shift of s*j and reduction modulo 2^s. The
combined running bound in Core.cell can therefore be checked just
once after adding terms, including those where a field was zero.
