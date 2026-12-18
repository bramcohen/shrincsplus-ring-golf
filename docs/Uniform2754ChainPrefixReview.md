# Earlier repair pairs and free continuation

This is a mathematical argument for the positive prefix contribution. It is conditional on charging the continuation at first use, without conditioning on terminal sites. The earlier labels are allowed to become selected markers. All times in this note are zero based.

## Freeze only positive witnesses

Fix the target, the ranks, and a schedule up to but excluding j. Use only required visits, centers and chosen departures in that prefix. Each earlier failure at s that is immediately repaired supplies both positions At(s,0,0) and At(s,0,1). Upper-bound that event by a sum over ordered pairs of distinct labels meeting those two conditions. Discard negative constraints on unused labels. For a fixed pair selection at every earlier failure the requirements are products of per-label indicators. The last disclosure for a label used at s is through site s+1, without revealing the direction there. A center without a disclosed direction stops at the center site itself.

Condition separately on these past paths through the last required site for each label, with no revelations for untouched labels. This leaves the unused ordinary directions independent, since the last required indices are fixed by the schedule and witness selections. A prescribed site d steps later has probability at most ceil(2^d/2049)/2^d. For d≥11 this is at most 1/2048 since 2^d/2048 is an integer. An untouched label starts with width 16, 32 or 64 and has the same bound once width times the number of direction strings is at least 2048. That is precisely the age guard for the primary marker.

## Scarcity

Fix one proposed marker at depth M=j+1+c or a specified earlier demand on its route. For each last disclosure s+1 write d=M−s−1, N=2^d. In coordinates relative to the target at s+1, the two repair sites have offsets σ·1023 and σ·1024 with the same sign σ. Their descendant sets are N consecutive residues starting at N times each offset. For 1≤d≤10 the starts differ by N modulo 2049. The arcs are disjoint, even after reflection.

For the primary marker orient the target's turn at j to the right. Relative to the propagated origin the target's first d−c bits give an odd integer. The sibling replaces its final one by zero. Multiplying the resulting even integer by 2^c and adding 1024+x puts the marker in [1024,1024+N−1]. A demand instead lies in [1023,1025+N], with the outer two positions restricted by the last target bit. See the [finite check](Uniform2754ChainPrefixReview.py).

* At d≤8 neither repair site can reach either interval. A direct visit, which leaves an offset of at most two at s+1, cannot reach them either.
* At d=9 the 1024 role is impossible. A single assigned direct owner is possible instead of the pair. Departures without ownership end at offset one and cannot reach a primary marker. For a demand the center at s is ten steps before M, so the existing noDemand argument excludes it.
* At d=10 at most one repair label can reach a specified point, by disjointness. If the date has a direct owner, charge that label instead. At most the additional unassigned departures require further payment. A start ending at a center at s+1 cannot reach either kind of point. The outer demand offsets use the final-bit condition here.

Because a slot has either an assigned owner or a repair, never both, the maximal ordinary tier counts remain one at distance nine and one at ten. This is a pointwise statement for a fixed destination. Do not maximize separately over possible locations and then add the resulting two label counts.

For r available labels and e additional departures at M−11 the sum of point probabilities is at most (r+4+e)/2048. This charges a base unit to each, three extra units for the distance-nine label, one for distance ten, and one for each additional departure. The old rate (r−2)/2047 + 1/1023 + 1/511 dominates (r+4)/2048 for r≥1. A surcharge factor 1+e/(r+4) suffices for this single selection. If all departing labels are included in the schedule and one is preferred whenever possible, e is at most the number of departures minus one, truncated at zero.

## Order of summation

Use this selection inequality uniformly over earlier positive witnesses, removing the selected label before the next choice. A reverse appointment followed by a marker on the same label needs the joint continuation rate from the appointment, not a fresh independent draw. Only after extracting a uniform bound can the earlier pair sums be charged by repeated application of exitBoth. Its mark argument allows the other later appointments and its positive sum counts ordered pairs. Keep any dependence on the departure schedule until those costs have been paid.

This does not justify conditioning first on a terminal tag, on a path-dependent choice of the winning marker, or on a later visit. The forward transfer must account separately for the first later use of each selected label. It must charge the excess departure factor for each appointment that can consume it, including any overlap with ordinary repairs. The treatment of the synthetic right branch and of mixed histories is still open.
