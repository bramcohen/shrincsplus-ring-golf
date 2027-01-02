# CERT.3.2.6.C — identify the priced tree sites with installed frame ranks

A TreeSite at a join chooses either an immediate
left or right child rank, or a site within one of
the child subtrees. Starting from frame j, assign
an immediate site to (2j, rank) or (2j+1, rank).
For a deeper site recurse under that child frame.
A leaf has no further TreeSite. This assignment
uses the existing rank order on each side.

The assignment always gives a strict descendant
of the starting frame. A returned frame appears
in the descriptor rows for the shape and its
rank lies below the corresponding output cap.
For an immediate site use the checked child-width
identity and the descriptor at the child's own
frame. For a deeper site use its induction
hypothesis and inclusion of the child rows in
the parent rows.

Conversely, take a row at a strict descendant
frame with a rank below its cap. Only one of the
two child row lists contains that frame when
frame numbers are distinct. If it is the root
of that child, the output cap in the row is
the child's own cap, which equals the parent
tape width. Form the immediate site on that
side. If it is a strict descendant of the
child, apply the induction hypothesis there.
To see that a row at a child's own frame
cannot be a deeper row of that child, observe
that every recursive descent increases the
positive frame number.

For injectivity, group the site sum by its first
side. Cross-side equality is impossible: the
two child descriptor lists have disjoint frame
supports, since the parent descriptor list has
no repeated frames. Within one side, its root
frame differs from all deeper frames. Two
immediate sites with equal rank coincide by
Fin.ext, and two deeper sites coincide by
induction. Thus the assignment identifies each
in-range nonroot installed frame rank with exactly
one TreeSite. For the installed shapes, descriptor
frame uniqueness and completeness follow from the
permutation with the range-indexed installed rows.

Keep scratch and offers outside this output map.
A double-tip scratch rank belongs to the leaf at
the same frame, using the leaf scratch family;
the root-offer ordinal belongs to its own finite
coordinate family. These factors can therefore be
projected independently when the full installed
stage tape is assembled.
