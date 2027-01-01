# Physical positions for the four-turn coefficient

Fix k, bucket, target and block z. Write B for the participant set
of HeavyMeeting, C for the labels at the initial site and A for the
labels in the marked edge test. For a participant with first meeting
d, membership in C is equivalent to d=0. Arrival at turn i is
equivalent to d=i+1. Indeed the next site is central and the previous
one is absent. By the meeting interval theorem the previous site
could only precede d. Conversely firstness gives the two site tests.
Every initial or arriving label participates by the witnessed site.
Thus B is the disjoint union of C and A, and its size is c+m with
c=number z and m=arrived z. All final labels are in B, so h≤c+m.

The physical edge is the union over the four arrival tests. Any
witness i is in WordTariff.support because outside that set
arrival_empty applies. Hence empty support forces m=0. If a slot is
forced at i, assume a specified actual witness u arriving on i.
This gives 1≤m and i in support, precisely the remaining legality
conditions. With no forced slot the two conditions are automatic.

For the enumeration take any bijection from Fin c to C. Remove
the forced singleton (empty for no force) from A, and enumerate
the difference by Fin (m−compulsory). Enumerate the singleton
or empty set by Fin compulsory. The disjoint union gives a
bijection from Words.Positions to B. Every draw starts in its
prescribed set, including the forced slot. Completion of unread
bits preserves starts and ranks. Apply physical_padded to this
bijection. Each completion is therefore in feasible at h with
common mask actual. The bijection is an index choice for a
fixed instance. Counting the multiplicity of the orderings in
the population average is a separate step.
