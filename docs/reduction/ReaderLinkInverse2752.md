# Recovering chain endpoints for the exterior reader

Use a separate reader table. The ordinary member table evaluated at
a zero-input endpoint need not be the terminal word of an adaptive
walk. Even a swap of two distinct words at the distinguished address
and the actual address would invalidate that inference. No change to
the sampled law or installed execution is required.

Given bank coverage hb, raw table r, installed hash H and ordinary
table y, define inverseTable hb r H y at d to be
(UpperWalk.undo r H D).reference hb d.val when cls d.val is some,
and y d otherwise. Thus every direct entry is unchanged, in particular
every occupied paid cell by occupied_direct. This makes the new
table usable with the old paid records on their support.

For l < 4, n < treesL l, tau hb l n of this table at i,j equals
project of the installed answer at any query on the mixed walk
of r,H with class endpointClass l n i j. Indeed cls_endpoint selects
the reference branch. Apply scheduled_terminal_of_undo with both
hashes H and the reflexive schedule. This also works for an ordinary
walk whose classified answers are installed by Scheduled, by replay
of the walk.

For equal r and two hashes H,G agreeing on every classified address,
the entire mixed hashes agree by cases on cls. Hence unmove r H and
unmove r G are identical, since only that mixed hash enters the
transposition. For a classified q the common moved address still
has its class by sameMove and movedClass. Thus referenceAt gives
equal reference words, regardless of the ordinary tables. Apply
this pointwise to cls_endpoint for equality of the two tau vectors.

In equal full frames the raw tables agree by projection. A classified
query belongs to the bank by UpperWalk.step and UpperWalk.bank. It
cannot be a hidden tree query because direct_tree forces cls none.
Hence frame_visible yields the required agreement. No assumption
that a zero-input query was made by the signer enters the proof.
This establishes endpoint agreement only. The HT3 cylinder and
the selected HT2 record must still be transported separately.
