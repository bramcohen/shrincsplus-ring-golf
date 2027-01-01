# Fix the synthetic owner state before any receipt

W21.199 at 8d5191e3f uses ReaderNormalizedStart2752 §1 at
b4e60d4d9 and the direct source of ReaderPhysicalNormalizedSource2752
at 62e02bb5d. For a fixed input, p and k : Fin (2^64), choose
the state b of localStart p k.val k.isLt input. Its specification
gives LocalSeek p k.val b, High from the same initial state and
the zero at 5120. In OwnerInputs override start only, using
this choice at the supplied projected carry k t p. The choice
depends only on the fixed input, place and carry.

For the resulting inputs, ReachedStart at any member is equivalent
to the following upper projection restricted to the same active
reached receipts.

~~~lean
(k t l.x.p).val = (Payment.result l.x .ht0).2.2
~~~

In one direction compare the two LocalSeek.target equations at
the very same state. In the other use the projected equality to
rewrite the target parameter of LocalSeek and retain High from
localStart. All other data and the installed trial stay fixed.
This separates the upper projection obligation from constructing
the isolated state.
