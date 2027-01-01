# Witnesses on the original draw (6.2.2.10)

Use the recipe d evaluated at Y = putCols k f (a,r) tag.
Form a request descriptor by updating d.raw with the small tuple
and ordinary choices of a term i. FullIndex and activeRequest
use just these fields, the large arcs and the date. No guard
order with positive mass on the original draw is required.

Every large arc is in the first pool on Y by minimal_exists.
Its marker is at date j+1+z with j < 28 and z < 6, hence
markerPins transfers the same witness predicate to a. For the
other positions assume orderedTerm at Y evaluated on a,r is
nonzero. Its first mass is nonzero, so smallSeen supplies the
small witnesses. Each ordinary factor must be nonzero by the
product zero rule. Apply requested to that single factor for
every Needs position. This includes genuine late coordinates
even when their sites lie beyond the range of markerPins.

Taking labelSpec for each position yields the least witness on
the original draw. At the retained large endpoint the witness
predicate agrees pointwise with its version at Y, so leastness
selects the same label. Nonzero termPiece implies precisely the
required orderedTerm premise by excluding its zero branch.
