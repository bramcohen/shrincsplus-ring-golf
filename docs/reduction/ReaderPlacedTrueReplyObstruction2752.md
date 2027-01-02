# Test the unplaced true-reply premise at one scheduled address

For a snapshot (u) and a scheduled class (k<total), let (q) be
its actual packet computed in the placed table. The schedule
classifies (q) as (k), so (q) cannot be a raw coefficient query.
If (d) is this query in the finite domain, the unplaced reference
therefore reads ((u.retained(d)).getD(0)) at (q).

The placement theorem instead reads the reference reply at the
class's distinguished canonical address (d_0(k)) at (q).
Thus the true-reply premise for this class is exactly an equality
between the retained value at the actual packet and the canonical
reference value. If the actual packet was omitted and the
canonical reply is nonzero, the two replies differ. The missing
actual word defaults to zero in the reference; placement supplies
the canonical word at the actual address.

This is an exact obstruction test. Guarding the distinguished
cells supplies the latter word but does not assert that the
actual packet with a different address has the same retained
word. The test concerns the true-reply premise, and does not infer
that the final normalized marks differ whenever one reply differs.
