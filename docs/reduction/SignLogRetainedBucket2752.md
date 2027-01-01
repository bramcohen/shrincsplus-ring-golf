# Preservation across root bucket scans

Extend Both by Origins for the left state. The two seek transitions
are memory equality and a change outside the record region respectively.
Apply Origins.same, then use Origins.tip, Origins.deep and Origins.indexed
at the three returns. On entering a root bucket, retain OffCursor from
rootPair alongside the inventory update. The latter only covers frames,
so alone it cannot imply preservation of a record at 0x104000.

Given Evidence at the start and Reach to a later bucket state, induct
on Reach. The base preserves the same certificate. At a step apply
Evidence.reach to the shorter path and use scan.out.off for an OffCursor
to the dispatch. Apply unchangedAnswer from the left callback to the
reload state. Each part gives Origins.same using the corresponding
Layout. With a nonempty list the offer state before the callback has
unchanged memory from dispatch, so Origins also holds there. With an
empty list use advanced on the cursor write and Origins.same once more.
Pass this to the new seeking state at row 1.

This does not prove equality of the two root residues. Directory's
membership condition At only establishes occupancy. A singleton in
the wrong bucket, with a link to its own terminator, meets that condition.
An additional invariant will track the bucket index of each record.
