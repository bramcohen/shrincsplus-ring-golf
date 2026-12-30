# Exact replay of a recorded failure

In Alias29.U2752.SignerLog.Reader.Replay, fix the same signer, hash
table, message and mark on both sides. Strengthen noSharedWin to

    theorem sharedFailure
        (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
        (left : pick mark a = some p) (right : pick mark b = some q)
        (bad : evalWithAnswerFn h (visit sk m sa a p) = Sum.inl f)
        (shared : addrEq f q p) :
        evalWithAnswerFn h (visit sk m sb b q) = Sum.inl f

For a third, second or first failure neither pick hypothesis nor root
is needed. Define flags X, Y, Z in execution order by the Boolean
components of r3, r2, r1. The three failure predicates are respectively
X = false, X = true and Y = false, and X = Y = true and Z = false.
This follows by evaluating the conditional chain for the eight triples
of flags and both possible owner outcomes.

* At third, sharing means matching the last coordinate. The top tree
  result has a single success bit before selecting any leaf. It gives
  the same X even when the two selected leaves differ.
* At second, sharing means matching the last two coordinates. The top
  tree and its selected leaf agree, so the same carry enters the
  same middle tree. Thus X and Y agree.
* At first, sharing means matching the last three coordinates. Both
  selected leaves above the bottom tree agree. This supplies both
  carries unchanged and all three flags agree.
* At owner, sharing means p = q. Apply pickedVisitEq using both
  tickets and the successful top. No claim of equality of physical
  traces or selected leaf carries at the failing stage is needed.

Consequently for any two picked failures at p and q with stages f
and g, if a picked place r shares f with p and g with q then f = g.
Replay both failures to r using the same third ticket and use
injectivity of Sum.inl. In fact p and q then share the stage address,
since each addrEq is equality of a projection. This describes precisely
when different records can cover a common picked place. It does not
assert that every place admits a ticket, or that replay occurs in the
actual scan after an exclusion.
