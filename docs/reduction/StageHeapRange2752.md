# CERT.3.2.6.C — range of the lower search target ordinals

A realized tip phase supplies TipAt from its checked
seek case. Its active frame is a nonroot leaf below
the installed frame count, and its current length is
strictly below its frame capacity. Both the scratch
rank (when present) and output rank use this length.
The scratch ordinal occurs only at HT1 or HT2, and
therefore always names a leaf of a double-tip stage.

A realized matched phase supplies MatchAt. Its
active frame is a nonroot join below the installed
frame count, with a current length strictly below
capacity. The sole assigned output uses that length.
This includes an append whose subsequent bucket test
refuses the record. The witness of room is at entry
to the phase, prior to reading its reply. All remaining
phases have an empty ordinal list.

Thus each assigned ordinal has frame in the installed
nonroot frame range and rank below that frame's
capacity. Moreover a scratch ordinal has a leaf frame
and is absent at HT0. Lift these facts over drawTrail
by induction on the phase count. If the starting
configuration is stopped the whole trail is empty.
Otherwise the existing head_step supplies a realization
of exactly succ from the present realization. Apply
the pointwise range fact to the head and the induction
hypothesis to the realized successor. This works for
every finite prefix, including prefixes extending past
empty stopped steps.

Taking the head or the successor does not require
old-square fullness. The range is the installed
capacity range. Relating this finite frame-indexed
range to the shape-indexed price arrays is a separate
embedding step, as is proving newness of the query
addresses on the stopped signer transcript.
