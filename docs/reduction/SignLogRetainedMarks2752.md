# Retain a suffix at every selected mark

Fix a lower layer l, selected flag 0, and column d < chains l. Let R be
rounds l. For an operation F(k,X) define Suffix F k n X Z by equality
X=Z when n=0 and by Suffix F (k+1) n (F k X) Z at length n+1.
Let P be any predicate on the mark state. A law for P and F requires
that each Turn at k<R, entered at AtMark with P and live X in registers
13–15, leaves P and live (F k X).

## Induction on ViaMarks

From a path starting at k with P and live X, obtain Z live at the end,
Suffix F k (R-k) X Z, and for each k ≤ j < R a node U represented by
the three words at slot l d j in the final state, with
Suffix F j (R-j) U Z. Representation is FoldRound.Represents, so the
upper word is bounded and the full 129-bit value is fixed.

At endAt take Z=X. At next apply the law, then induction. Prepending one
step is exact since R-k = (R-(k+1))+1. For j=k the turn saved X at that
slot. The rest preserves its three words by earlierMark and ViaMarks.frame.
For j>k use induction without changing the memory witness.

## Final save and endpoint

Body.path adds a save and an endpoint after the induction. The final
save writes Z at j=R without a hash. The suffix there has length zero.
The other slots survive by Saved.frame, then all slots survive by
Endpoint.bank. Registers 13–15 survive the final save so Endpoint.lo,
mid and hi give the same Z in the endpoint table. This yields a single
endpoint and all inclusive suffixes without an assumption about digit
positivity. Later chains preserve each mark by Via.frame, since even
slot d R precedes slot (d+1) 0.

For the initial live condition, SmallAcc gives value < 131·2^121 < 2^129.
Taking this value modulo 2^129 changes nothing. The upper register is <2
and the representation equation is the definition of LeafPoly.value.
The proof of SmallAcc uses the same coefficient and evaluation point
bounds as Chain.small. The remaining obligations are the concrete plain
and fold laws and the relation of the mark reads to the retained wire.
