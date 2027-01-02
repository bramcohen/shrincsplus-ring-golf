# Bracketing the independent observations (6.2.2.13)

For observations P,Q on atom tests use pairObs P Q, denoted P*Q.
For any P,Q,R this product is associative. Expanding both sides
keeps the nesting of P,Q,R unchanged and only moves parentheses
in combine. The mask component is associative by bitwise AND,
the count by addition, and the multiplicity by multiplication.
Evaluation at (15,0,1) is the identity on each side since masks
are four-bit words. No interchange of independent samplings,
linearity or positivity is needed for these identities.

Thus nestedObs P (xs++ys) is the product of the two nested
observations by induction on xs. A list of n positions with a
common observation Q has observation repeatObs Q n, by appending
one element on the right. Apply to the concatenation of the
compulsory list, the entering list and the extra list, with
observations digitObs b t M.force, digitObs b t 0 and the
enabled-date sum respectively. With lengths forced M, c, m, the
result is tableObs b M c m t, including the leading unit.
This identity concerns the list after the extra dates are summed.
A prescribed individual extra date is a single summand only.
