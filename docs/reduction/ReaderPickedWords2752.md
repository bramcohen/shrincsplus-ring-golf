# The two selected trails in one final heap

W21.139 transcribes picked_words in NonceLowerCallback2752 at
c8f5683c7. Keep the signature there, including possibly different
Inputs for the two Won witnesses. Only the common final heap matters.

Take the two RootHit states t,u and their two views v,x. Use the
canonical trail pairsOf l p t. The register equations for v are its
view fields. For x compose the view with RootHit.same backwards.
As in opp, for every internal j use chosen_slot at j+1 and compare
offset 16 by view_words on v. For x also use words_eq backwards.
This moves trail_pairs to each view by trail_move.

Within either state compare the given Picked against this moved
trail by induction on depth minus j. At the root, x17 and x18 give
both components. At j below depth the inductive equality at j+1
gives the same chosen pointer under the same route bit. Apply
children in this same state and both next equations to get equality
at j. Thus both Picked pairs agree with the canonical pair through
depth. For either component of the canonical pair use pairs_slots,
view_words at v, words_eq from t to u and view_words backwards at x.
The three word equations are exactly displacements 0, 8, 16.

At a receipt take pickZero, pickOne and pickTwo from its own
KeptHead, matching the actual first states used in MatchedChoices.
Transport only the place index of the right Picked by Shared.place.
At depth zero take the word at offset 16 of the chosen record for
Lower.nonce and both low words of the opposite record for Lower.label.
For q below count take the sibling at count minus (q+1) plus one.
This is within depth by row_eq and lower_count. The two low words
give the raw lowerNode. Each comparison unfolds the route bit at
the common place, without equating opaque pair functions outside
the proved depth range. Consequently the same reached match producer
can omit lower and lowPath. All other observations and both Reached
hypotheses stay in scope.
