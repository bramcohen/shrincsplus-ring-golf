# Assemble the installed catalogue clock from the priced tree

Fix a layer, an installed catalogue (M), a priced residue tree and a
root demand (T). For each join assume its modulus is the installed
modulus at the same frame. Assume the two old child prefixes of (M),
projected at that modulus, are the two tapes of the join. Finally
assume the full old square supplies that join's demand. The supply
hypothesis can come from `OldDemand` in the coupling branch or from
`FullOldSquares` and validity of the priced shape.

## From ordinal answers to old child prefixes

For a child of a join of old width (C), suppose its catalogue list
has length at least (C). Let (a_k) be the answer corresponding to
its final output at each rank (k<C). Suppose the label at rank (k)
is the appropriate decoder applied to (a_k): `labelDec` for a join
output and `tipDec` for a tip output. Suppose that side of the residue
tape at (k) is `resMod` applied to (a_k).

The projected catalogue prefix and the listed tape both have length
(C). At (k<C), the catalogue value projects to `resMod` by
`labelDec_shadeFin` or `tipDec_shadeFin`. The latter uses the modulus
of the tip's parent, which matches this join's modulus. Conversely,
the tape's listed value at (k) is the value at its `Sum.inl` or
`Sum.inr` coordinate, since the range index is below (C). List
extensionality gives the required equality for the side. Using only
the first (C) ranks is necessary at the enlarged HT0 frames.

This is a pointwise interface. An exchange theorem for a consumed
site identifies its exchanged answer with the physical hash reply.
For sites the program never consumed, applying that theorem would
have no membership witness. A proof that uses a completed catalogue
must separately connect those unconsumed sites to its completion.

## Assign the frame demands and cutoffs

Starting at ((1,T)), visit a subtree at frame (j) with demand (d).
At either kind of node, record (B(j)=d). At a join with tape (r),
record (mathit{cut}(j)=operatorname{reach}(r,d)), then visit the
left child at ((2j,(mathit{cut}(j)+1)/2)) and the right child at
((2j+1,mathit{cut}(j)/2)). At tips the cutoff is unused and can be
zero. This is a structurally recursive traversal of the priced shape.

One implementation emits triples of frame, demand, and optional
cutoff. Induction on the shape shows that its frame projection equals
the frame projection of `frameDescriptors`. The sorted layout lemma,
with the root put back, then gives a permutation of the list
([1,ldots,mathrm{count}(l)-1]). In particular, the emitted frames
are distinct, and every internal installed frame appears at a join.
Reading a demand or cutoff from the resulting association list gives
the recorded value for each emitted frame. The uniqueness is needed
when this lookup is used for the children of an arbitrary join.

At a join, `catalogue_reach_supplies` converts the old tape supply at
(2C) into (B(j)) discoveries by (mathit{cut}(j)) in the
installed catalogue. The equations for the two child entries give
both child inequalities of `CatalogueClock`, with equality. The
same equations and the recorded demand at each node give
`FrameBudgetFollows` by structural induction. Thus the two
certificates in `ht_catalogue_search_bill` use a single assignment of
(B) and (mathit{cut}).

At the root, use the number of priced offers actually covered by the
ordinary pass for (T). The successful priced-clock theorem
identifies that number with the physical offer count. An overrun
belongs to the priced-miss event, so no root budget at the overrun
length is needed for the ordinary moment bound.
