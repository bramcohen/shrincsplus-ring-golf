# Charge old-square shortages at the existing fixed sites

An installed join can meet its old output cap using the enlarged
child lists even when the old square cannot supply that cap.
For example, compare residues by equality, use old child width
one, and let the installed children be ([0,1]) and ([1,0]).
The old square has zero discoveries. The full square has two,
so the installed join can successfully produce one distinct
output. Thus installed model success alone does not imply
`FullOldSquares`.

At a priced join let (m) be its old child width and (c)
its old output cap. Suppose its two completed child lists are
(L,R), each of length at least (m). Each child has a slot
entry theorem giving its decoded label at rank (k<m) from
the corresponding nondraw word. Form the two embeddings of
these first (m) child slots into the whole nondraw array.
They are exactly the left and right embeddings used by
`joinNodeFixedSite`, and they are disjoint.

The discovery count at half-step (2m) is the fixed-site match
count, by `disc_length_eq_cntS` with these two embeddings and
the child's slot entry equations. The equality is valid for the
installed lists, because the half-step only reads their old
prefixes. Consequently a discovery count below (c) at
(2m) is precisely the existing fixed-site shortage predicate.
No comparison with the full installed discovery count is needed.
The existing `joinNode_fixed_short` obtains a weaker implication
about full-list failure by using the same equality followed by
monotonicity.

For the probability bound, charge an old-square shortage to this
same fixed site, even if the installed join succeeds. When both
the full-list failure event and the old-square event are needed,
their local union is still contained in the same fixed-site
shortage event, since the full-list failure implies old-square
failure whenever the child lists exist. If a child evaluation
is absent, use the existing descendant failure cover instead.
The tree induction should retain the fixed-site identities so
the two uses of the same local event do not introduce a second
charge.

Among HT joins whose child widths changed, the two nonroot
joins at frames 2 and 3 in HT0 use old child width 2430 and
installed width 2540. At the HT0 root the old child width is
10611 and the installed width is 11800. The root's old supply
is already part of the root Good test. HT1 and HT2 have equal
priced and installed child widths. At unchanged child widths,
a successful full child list has exactly the old width and the
full/old square distinction disappears.
