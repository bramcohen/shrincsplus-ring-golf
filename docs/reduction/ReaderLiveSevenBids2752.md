# Pricing the chosen answers at all installed keys

## Approach and estimate

Retain the minimizing targets during the bid construction.
The estimate is one Lean module. The earlier projection gives
existence of some feasible family. Here we identify a particular
one that preserves every designated answer.

## Worked argument

For every key use the active bid on row 7 whose target is exactly
the selected predicate. The measured source entry for row 7 gives
fee floorQ by row7_fee_eq_floorQ. Its guard fits by the already
proved capacity inequality. These facts quantify over every key.
In particular no observation of a key, nor participation of any
specific copy, is needed for its full fee.

The installed row test pays all live points for empty targets.
Apply pays_iff with the same row function to move to the minimizing
targets. For a required live point choose its usability proof from
gridCovered. By proof irrelevance this gives copyCovered on its
sharedGridCopy. Apply copyCovered_iff with the capacity proof.
The paid atom has exactly that same copy and prefix. Therefore
the assigned leaf marks this point. This gives both price and
mark for one explicit bid function, and coverage_iff gives a
mark edge for each nonsignalling required point. The price is
simultaneous over arbitrary subsets of live points, including
all preimages of a contested key. The missed mass estimate still
requires a numerical argument.

## An explicit projection

The estimate is no additional module. Keep the source leaf
function, the constant row and the minimizing target function
as the three fields of VisibleSource. For the projection use
projected on those leaves and liveSevenBid. The payload, lookup
and partial replies survive the update by reduction. The
selected bid equals actualBids of this projection at every key.
Transport the aligned opening with tag_opening and the matched
paths with projected_paths. Apply charge_bill with the two
components of live_seven_joint on the same grid index. Thus
the rate and mark inequalities and the final bill refer to
the explicitly chosen answer family even before forgetting
the projection's identity via existential introduction.
