# CERT.3.2.6.C — double-tip scratch sites in the installed frame layout

LeafScratchSite contains the finite scratch ranks at
each leaf. Assign a leaf rank to its frame and the
same rank. At a join, follow the side of the scratch
site to frame 2j or 2j+1 and recurse. This is a
different coordinate family from the TreeSite output
rank even at the same leaf frame and ordinal.

Every assigned scratch site has a modulus-zero row in
the shape's descriptor list, and its rank is within
that row's cap. At a leaf this follows from its own
descriptor row. At a join use the induction hypothesis
for the relevant child and the inclusion of that
child's rows. Conversely, a modulus-zero row is a
leaf row when every join modulus is positive. A
structural check proves that property for the three
installed shapes. At a join the own row cannot be the
given zero row, so descend into the child whose
descriptor list contains it. At a leaf form the
scratch site directly from the rank inequality.

Injectivity follows by structural induction. At a
leaf use Fin.ext. At a join the left and right frame
supports are disjoint by uniqueness of the shape's
descriptor rows. A collision is thus within one
child and the induction hypothesis applies. Transport
the row condition to the installed schedule using
the already proved permutation. Its zero-modulus
frames are exactly the tip interval. This gives an
equivalence between LeafScratchSite and installed
tip frame ranks; only HT1 and HT2 use this factor
for actual scratch queries. HT0's single tip uses
the ordinary output factor alone.
