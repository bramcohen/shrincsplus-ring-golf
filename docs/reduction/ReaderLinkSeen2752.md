# From observed entries to the actual first-read bound

Fix a usable point of S and the two key halves. Suppose the public
history through Q−6 agrees with the session history of the actual
padded compiler at the final table. Only equality at that endpoint is
needed. No hypothesis about states before the endpoint is required.

Let read q v be a member of this history. In a real run of n steps
any such member comes from an ask q at some j < n and has v = h(q).
Induct on n using walk_step. The last step either leaves the history
alone, prepends an issue, or prepends a read containing its exact
hash response. In the last case a new occurrence comes from index
n−1. All earlier members are covered by induction.

Assume q belongs to the hidden tree set of the full setup frame.
It is therefore in D. The observed ask at j returns localCell q
in the address trace. Choose the least such j below Q−6. This is
precisely the first-occurrence witness in wholeRead. Its value is
the final table entry since extend agrees on D. On usable rows
Draw.lastTable is the restriction of Draw.oracle, so the value is
also the one used by linkSeen.

Apply this argument at the three key addresses. At a matching key
off exteriorL, exterior_key_order gives strictly increasing first
indices. Each address must satisfy the hidden-set premise individually.
Membership in a service history alone cannot certify this premise.
