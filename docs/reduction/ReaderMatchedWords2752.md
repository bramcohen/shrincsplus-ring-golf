# Same-tag matched tables agree at every unframed coordinate

Use the `matchedCopies` and `freshTag` of Uniform2752NonceMatchedCopies.
Its existing premise `decode` identifies the entire tag record
`tags (label y)` with `freshTag ... y` for each fresh row y, not
only the cleaned table. For two copies of the same tag, projecting
this equality to `spliced` equates their actual fresh tables
after `spliceMsg`.

Fix an unframed query q. If q is outside D, both ordinary tables
use the same default. If q is in D and belonged to
`msgCoordinates`, the image witness would give some pair l with
`q = msg l.1 l.2`. Then `frame_eq` would give `frame q = some l`,
contrary to the unframed condition. Thus `spliceMsg` leaves q
unchanged. Evaluate the spliced-table equality at the coordinate q.
The lifted member table at either member is exactly the corresponding
fresh row table, so the installed ordinary hash values at q agree.
This works even at low byte 3 and at quarter coordinates.

For a query outside low bytes {0,4,231}, the ordinary rule returns
some of that hash value by ReaderBackgroundHeaders2752, irrespective
of history and any Form test. Hence equal tags suffice for common
optional results at every such unframed nonpadding query. Applying
`words_of_optional` gives the corresponding `WordAt` test.
The matched-copy consistency premise can therefore be restricted
to {0,4,231}, together with the existing padding, frame and signing
premises. In particular no additional byte-3 hypothesis is needed
when this exact `decode` premise is available.

Agreement of background hash words at the three remaining headers
does not identify gate membership, availability, or the values
supplied by the recorded cells. Those source facts remain open.
