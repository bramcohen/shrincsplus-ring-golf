# Ticket support for the interval price (6.2.2.10)

For each helper x the word lastBit on the outside part of
splitVector is Event.turn x on Fin 45. For positions below 44
this is the stored core word. At 44 it is the first terminal
column bit by sample. Prove by Fin.lastCases. It follows that
tapePiece on the outside of splitAll is exactly read of the
actual Event.path at the interval start and length. For an
endpoint test from site X to Y, use position on that path and
the two recorded sites. A prescribed-word test needs just the
recorded turns. Neither test inspects a dummy bit.

Suppose g is zero off initial pattern I and every nonzero draw
has g ≤ a for a nonnegative, the prescribed target core, the
word tests on the actual reads, and all block digit tests equal
to one. Require digit tests nonnegative. Apply wordMean with
constant label maps. Pull back an arbitrary split draw. If g is
zero the product bound follows by nonnegativity. Otherwise the
initial centers give the owner equivalences via startsSite,
the preceding read lemma gives every interval test, and applying
splitAll after its inverse returns the assumed digits. Thus
the product of tests is one and wordRest equals a. This yields
the startMean bound using only implications on nonzero draws.
