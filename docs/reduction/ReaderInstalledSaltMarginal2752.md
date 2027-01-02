# Restore independent starts at the actual installed salt addresses

Fix the secret column key and a domain containing the actual signing
salt queries. The query indexed by a message is `Installed.saltQuery`.
It is injective because `saltWire` recovers the message as
`saltPayload` of that query. It never coincides with an installed
coefficient request: the salt query has low byte two by `salt_value`,
and coefficient requests have low byte one.

For an ordinary table (x) and an independently sampled start vector
(s), write (s(m)) into the low 92 bits at the query for (m).
Keep the high bits there and all other table entries. Alongside the
new table return the old low starts at those same queries. This
operation is an involution on pairs of a table and a start vector:
`start_write` recovers the new starts and `write_back` restores
each old word. The salt query injection ensures that exactly one word
is changed per message. Thus the uniform joint mean on these pairs
is unchanged. The operation is also a permutation on each fixed
restriction to the nonsalt coordinates, since it changes none of them.

The same involution preserves the installed coefficient fibre. More
explicitly, its salt replacement commutes with installation of any
fixed raw ticket: compare both tables at a salt address using
disjointness from coefficient requests, and at any nonsalt address
using the untouched equation for the salt replacement. Uniform
expectations of all tests of the actual installed table therefore
agree before and after the independent start restoration. This is
the salt-word factor of the physical marginal, with the high bits
left in the original word and the old overwritten low bits retained
as multiplicity.

This transport uses genuine salt queries of the actual column. To
use independently restored starts from a particular service selector,
one still needs that selector's start law and its dependence on the
other conditioned data. The salt and seed marginal of the early
posterior draw does not establish independence for an arbitrary
late selection.
