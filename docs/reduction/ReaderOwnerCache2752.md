# Retaining the owner menu computation

The controller records the cache contents of two runs as equal. Equality
alone cannot determine the contents. For example two identical live
quarters with nonce zero, zero mark and arbitrary equal root satisfy the
payload tests regardless of what the hash returns. Likewise OwnerMenu.Back
uses its intermediate state only through reply. Replacing the state by
one with different word 4320 under a constant oracle preserves Back but
can change the query. Hence retain provenance inside the construction.

## Persistent assertions

Use Retry.A5.Cache with fixed hash q, place p and left state a at the
beginning of the owner pass. History q p a L s records KeptCopy a s
and births for each live slot. At a slot retain its live root triple,
mark triple and metadata word as equal to those of a historical
MenuChain.Done output. The Done computation uses Chain.Header p hdr.
For a quarter (o,i,j,n) the input registers point to row o i j and
that address plus 32. Its input has KeptCopy from a, the low metadata
is n, and the spec uses serial o i j, degree at index 1 and nonce n.
For a half (o,i,k) retain the two live quarter slots (o,i,0,l) and
(o,i,1,r), the packed Points equation, and the input register equalities
to the quarter addresses. The two input loads agree with their current
loads. Its spec uses parent o i, degree at index 0 and nonce zero.

The empty assertion is reflexivity. History.move follows by composing
KeptCopy and the retained triple and metadata equalities with Unchanged
on live slots. The child load equalities compose using Unchanged.root.
The same proof gives weakening to a larger set for each old slot.
A fresh fill at x preserves every old slot y because distinct slot
intervals are disjoint, and the frame of Done covers every such byte.
At x retain the actual Done proof, with reflexive output equalities.
The quarter Arm gives both registers and the nonce. The half join has
unchanged memory and gives both registers, and the two live quarter
loads are unchanged by the fresh store. A link write at a cold
destination preserves live slots by Keep.coldStore.

## From one append to an arbitrary later tip read

Carry the following transition on the left through the paired execution.
It consists of preservation of all old slots and the implication from
the old History to the new History for every a. Identity and composition
are pointwise. Quarter and half hits preserve all live cells. Misses
compose the preceding cold writes and fresh fills. Side setup and
linking preserve the cache outside the cold slot. Compose the two
sides in order, using inclusion for the first side. Keep the actual
halfSlot witnesses from each side, including owner and side indices.

At root setup z, the two pointers determined at entry s point to these
live halves and word 4320 agrees with s by KeptCopy. RootQuery retains
this word equality and equality of both loaded triples between z and
the current state. The root packet reads only those six words and
4320 together with the owner argument. RootAt wraps the same existential
Back, Done and Result as Extended.history, adding RootQuery for that
very same z. It keeps entry and original output fixed. Its move theorem
composes the two load equalities with Unchanged.root and uses live set
inclusion. Thus the root return and append, which preserve the live
cache, give Birth with fields advance, keep and root. The tip loop
can propagate RootAt in the ledger and History alongside the ledger.

The strengthened Append.runBorn has the arguments and price of
Append.run. Replace Extended q M s t u v tip f b n by
BornExtended q p L M s t u v tip f b n extending it with
Birth q p L M s u tip f b n. Here L is the incoming live set and M
the outgoing one. The transition uses the same paired paths throughout,
so requires no uniqueness assumption about arbitrary intermediate states.
