# Deductions depend only on the strict prefix

Use the positions of HeavyRecordRecovery in the chronological order
of HeavyRecordPrefix. For first markers the excluded set consists
of labels at the strictly earlier marker positions. For an ordinary
arrival slot of block z use the union of the entering labels of z
and the labels at strictly earlier ordinary arrival positions in z.
Take the empty set for other requests. A forced arrival is not
counted in either part of the ordinary deduction.

To define these sets on the prefix state, at each active state choose
any passing row inducing it. Use that row's labels in the formula.
An inactive state has empty exclusion. Two representatives of an
active state agree on every earlier request label by evaluating their
equal pre states. This proves independence for the first markers and
for the earlier ordinary slots of z. To see independence of the entering
set, repeat the induction of HeavyRecordCarry only as far as the start
of z. For each strictly earlier block w, every ordinary position in w
is already known. If w has a compulsory lane its near marker was at
the corresponding turn of w and therefore is also earlier than every
request of block z. This identifies the forced set in w. No knowledge
of forced sets in z or future blocks is needed. The common initial set
and the endpoint recurrence now give equality of the entering set at z.

On actual rows the marker names are injective by the joint marker
assignment. The labels at entering and ordinary slots of z form an
injection on their disjoint sum by the listing. Consequently none
of the excluded labels is the actual next name. Their cardinalities
are respectively the number of strictly earlier marker positions,
and C plus the number of strictly earlier ordinary slots of z, even
when some entering lanes exited before the turn in question. These
formulas prove fits and size of Log.Budget without allowing the
chronological process to inspect any future label.
