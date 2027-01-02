# Distinct directions in a conditional schedule

Fix a history, its block target words, and one realized vector of names
in HeavyOwnerSchedule. Each block has an injection from its lanes into
the q labels, as provided by Meeting.ordering on an observed block.
For every lane take its local read set. On an ordinary arrival only,
adjoin the turn just before the start recorded in that draw. The
supported-start condition says the start is the successor of a local
turn. This turn is strictly below all reads, so this adds exactly one,
even for a start at the end of the block. Forced lanes contribute no
extra position. The cardinal sum for the block is readTotal plus the
ordinary arrival count by splitting the lane sum into its three parts.

Map each such local turn i in lane a of block z to the label of a
and absolute date 4z+i. Equality recovers both z and i by division
with remainder, and then a by injectivity within z. No disjointness
between names in different blocks is required. The total domain
size of this injection is lengthRead plus the sum of plan.extra.

For a schedule let its covered dates be the union of the first run
interval and the half-open intervals from every later leg start to
its stop, empty on unused labels. Their cardinality is at most the
prescribed length by subadditivity. If every requested coordinate
above belongs to that label's covered dates, the injection lands in
the dependent sum of these finite sets. Cardinal comparison proves
the size premise of Owners.records. This needs no disjointness proof
for the receiving intervals. The fixed-direction requirement on each
of them remains exactly the one in HeavyOwnerSchedule.
