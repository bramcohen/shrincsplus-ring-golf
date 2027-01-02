# HT3 verifier path and physical row numbers

Let f be the last coordinate of the place, K its profile, C = topCount K,
and e = HT3.key f. With f < 312 we have C = 7, shallow = 0 and e = f.
Otherwise C = 6, shallow = 1 and e = f - 156. In either case
HT3.leaf f = 2^(C+2) + e. The verifier leaf index equals e since the
cutoff is 312 and its adjustment is 156. The tree word is zero since
the packed place is below 2^37.

The first merge is at row HT3.leaf f / 2 with header
mergeHeader 2 3 (e/2) shallow. This is a finite identity on f < 412,
with the deep rows 256 through 411 and the shallow rows 206 through 255.
At verifier step m < C the children are selected row HT3.node f (m+1)
and its sibling. Their parent row is

    j = HT3.leaf f / 2^(m+2) = 2^(C-m) + e / 2^(m+2).

Divide the leaf decomposition, using the fact that 2^(m+2) divides
the first summand. Similarly at depth m+1 the extra summand is even,
so the parity of the selected row equals that of e / 2^(m+1), precisely
the shifted verifier direction. The two possible parities give ordered
children (2*j,2*j+1), by node_split and the definition of sibling.
This holds also at m = 0 of the leaf selection with direction e.

To check the irregular modulus and header table it suffices for each
K and each m < C to check only parent rows j from floor(L/2^(m+2))
through floor(U/2^(m+2)), inclusive. The leaf bounds (L,U) are
(512,823) or (412,511) according to the branch. The row header must
be the fold header with index j - 2^(C-m) and height shallow+1+m.
The row modulus must be pathMod K (start K 4 + m). Both checks use
finite enumeration of rows, independent of the machine trace. The
leading modulus is 1 in each branch. The second step uses rows 64
through 102 or 51 through 63, in both cases with modulus 16.

Apply WalkCopy.pairAt to the parent with the ordered children. Since
both profile width and repeats of group 4 equal C, this gives all
later writes. For comparison apply WalkCopy.tagAt to each child,
divide each child index by two to get j and rewrite the moduli by
the same table. WalkCopy.pairTags gives a common tag. This proves
Compared even before excluding modulus one. The first write uses
the same row identity with the leaf operands, whose identification
with the tip and sibling token is a separate obligation.
