# R.13.6.2.u6 and u9 — count middle edits by word pairs

[Reader count criteria](ReaderSeededQuotas2752.md)

## Approach

Keep the excluded labels and the assigned word on each row. Remove
the edit and undo functions by partitioning their specifications on
the old word and replacement word.

## Estimate

Estimated scope is one independent finite lemma and one installed
specialization. Measured by reading MiddleEdits in
ReaderInstalledMiddleEdits2752, the exact exclusion limit is 24 labels.
No rounding, increase in the limit or change to the fee is needed.

## Worked argument

For a given step take the rows with a middle event and a fresh source
offer of their own value. Keep the exclusion bound and require the
assigned word to encode that value for every such offer. Write a for
an old word and t for a replacement. In the source fiber count those
rows assigned a and permitting t. In the destination fiber count rows
assigned t with a fresh offer of the encoding of a. The exact test is
that every source count is at most its destination count.

The edit at t sends the first fiber into the second and undo at a is
a left inverse. Conversely choose an injection and a left inverse for
each pair of fibers. Extend each to the carrier by the identity off
the relevant set or image. A forward move knows a from the source row
and t from its argument. The inverse knows a from its argument and t
from the destination row. Thus the chosen inverses do not conflict
when different pairs share rows. The offer value required at the
destination follows from the retained source encoding. If the carrier
is empty, identity still provides a total default.

The exclusions, word assignment, offer encoding and fiber counts remain
gaps, as do the other transfer inputs. The equivalence alone supplies
no unconditional numerical bound.
