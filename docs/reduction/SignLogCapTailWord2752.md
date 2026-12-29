# Which word changes on a successful append

A bucket end is either a head cell outside the record intervals or
the address at offset 28 of an old entry. In the second case the
aligned store is exactly at offset 24. If two allocated records are
equal or occupy disjoint 32-byte intervals, this address cannot be
one of their payload or child words. The head case requires the same
three inequalities for the pool of allocated entries.

Both stores lie in the list area. They therefore leave the selectors,
menu data and high bank unchanged. The subsequent END update is in
the child frame, strictly below the owner lists. These two writes
together preserve the read footprint of every allocated tree.
