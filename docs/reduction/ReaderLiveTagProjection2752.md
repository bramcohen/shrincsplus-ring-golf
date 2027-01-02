# The tag projection on the full live grid

## Approach and estimate

Apply installed_tag_projection to copies indexed by the live grid.
This avoids choosing a representative price for a copy with several
preimages. The estimate is one module. Row 7 and Q at least 6
are the exact parameters of the preceding grid test.

## Worked argument

Take each live point to its sharedGridCopy and use that copy's
prefix and suffix. A seeded index exists. Its padded grid point
supplies a live carrier and two halves, proving nonemptiness.
This witness is used only for nonemptiness. Every live point,
including every choice of halves and spare coordinate, stays in
the domain of the price and mark tests.

Member alignment and observed fields restrict along sharedGridCopy.
The catalog update leaves game and salt unchanged. Desk agreement
restricts along the same map. The paid atom function equals the
observed atom function by sharedGridCopy_atom pointwise. Thus the
same row test supplies the mark allocation and price for this
indexed family. The installed projection theorem supplies a common
balanced bid and source. The bids chosen by the projection may
differ from the original targets but must mark every required
point. The required predicate remains coverage by the minimizing
family on the original grid. A numerical bound on its complement
is still a gap.
