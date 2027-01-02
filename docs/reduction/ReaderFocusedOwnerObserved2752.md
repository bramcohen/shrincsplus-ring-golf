# Replaying the focused owner on its observed dependencies

Fix a fitted trial, an exact reached paid offer at place p, and the snapshot's
shifted ordinary table y. Let g be focusedOwnerHash p y, and let b be focusedEntry
at the carry extracted from y. Suppose the exact b satisfies LocalSeek for the
paid HT0 result. Write z for physicalZeros of the paid offer, H for its hash,
and L for vectorAt p z H. The physical focused oracle is f = Ordered.focused p z H.

For each r with Ordered.observed p z H b True = some r, assume that f and g
agree at ringQuery (Ordered.dependency L o t i k) whenever r.present o t i.
This asks about each dependency of the ranks in the actual observed endpoint.
The dependency coordinates use L, so there is no further condition on the
candidate label vector at unexamined ranks.

The start specification supplies High for b. Apply
deterministic_normalized_observation to the actual ReturnedOffer, LocalSeek,
High and True. This produces r with the required observed equation.
Unfolding observed gives checked p f b True (Ordered.allowed L) = some r.
At a query in Ordered.allowed L r, either:

- The query is public at p. Ordered.focusedSame identifies f there with H,
  and the fitted public read lemma identifies g with the same H.
- The query is a ring dependency of a present rank in r. The assumed equality
  applies directly, without evaluating candidate labels to select that query.

Now apply Ordered.checkedReplay, with upper condition True and a target
permission predicate that admits every query. It gives
checked p g b True (fun _ _ => True) = some r with the exact same endpoint.
By Ordered.checkedSome its witness satisfies At Ordered.zeroExit g b. The
paid base's ownerExitOne is exactly this first-resume condition for g at b.
Thus the actual reached offer implies ownerExitOne under LocalSeek and the
observed-rank agreement premise. This argument leaves the construction of
LocalSeek and the provenance of the examined ring replies as open obligations.
