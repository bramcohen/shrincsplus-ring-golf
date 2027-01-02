# CERT.3.2.6.C — installed frame dimensions and price shapes

Number the frames by the heap convention: root 1,
left child 2j and right child 2j+1. Read the
modulus and output cap from the corresponding
shape node. A leaf has modulus zero and its own
output cap. For the root, compare only the modulus
and use zero for the list cap: the offers have their
separate finite coordinate type. At every other
node retain the actual output cap.

For HT0 use installedHT0Tree. Its first two child
widths are 11800 and 2540, and its deeper dimensions
are those of the old HT0 price shape. For HT1 and
HT2 use ht1 and ht2. In HT1 keep the nonuniform
branch: frames 248 through 255 have modulus one
and output 81, while their children at 496 through
511 begin the next capacity interval. Replacing
that branch by the regular tree would produce a
different table.

Traverse each shape recursively and sort the
(frame, modulus, output cap) rows by frame. The
result equals the installed schedule at every frame
in the range 1 through count−1. The comparison is
a closed finite equality. Separately check by
structural traversal that the child width at
each join equals both children's output caps. These
are independent checks because the child width
belongs to the incoming rank tape while the shape
row gives the outgoing rank cap.

I checked the two equalities with an independent
integer enumeration of the given shapes and the
installed schedule. The frame counts including
the root are 1023, 1983, and 1023. The nonroot
output totals are 98224, 101520, and 101064. The
leaf frame counts are 512, 992, and 512.

For every tip frame j, the parent j/2 has modulus
one. In HT0 and HT2 the parent interval is
[256,512); in HT1 it is [496,992). Thus all tip
tags agree at the parent despite the different
limb widths of single and double tips. This is
only a tag identity; it does not replace the
duplicate-record check on the actual stored
payloads. Nonleaf rows keep their printed moduli.
