# The endpoint table needs only a growing prefix

Fix h,a,w,l,v and let Y : PairWrite.Ends be the actual complete
endpoint table. Define Agree n xs Y by equality at every j < n.
Use p = (layer l.val).plain. We need no values of Y beyond p+8.

## Local suffixes

A PlainRun at address q, step st, count n, input x and endpoint z
requires x = z at zero. At n+1 recurse with st+1 and n on
ChainDigit.advance (h (q.query st x)). By induction this gives
evalWithAnswerFn h (ChainDigit.ideal q st n x) = z. The successor
unfolds the bind and hQuery. Require this relation for j < p at
the address, start, digit and marks of FirstPlain.endpoints with
z = Y j. This establishes Agree p.

For i : Fin 9 define Filled similarly with FoldRound.result and
Absorb.query l i Y q st n x at n+1. This uses schedule i n, the
remaining count after subtracting one. For any xs agreeing through
PairWrite.need l i, Absorb.ideal h l i xs q st n x = z.
To prove it put b = schedule i n. Absorb.schedule gives b < slots l i.
Using used_mono on b+1, used_next and active gives

    used odd b + takeCount (padding odd b) ≤ need l i.

The left endpoint is in the prefix. The right is zero on padding and
otherwise its index is also in the prefix. Thus the two pair arguments
are equal. Apply ideal_step, rewrite query by that pair equality and
invoke induction. At zero use ideal_zero.

## Append induction

Require Filled at each i with address of PairsEnd.append, its start and
digit, the literal BitVec.ofNat 129 (PairsEnd.tip w l i), and endpoint
Y (p+i.val). Before i the invariant is Agree (p+i.val) xs Y.
It implies agreement through need because 2 * Row.delay i.val ≤ i.val
by the three delay cases. Apply the suffix result. Absorb.put preserves
the prefix and appends exactly Y (p+i.val). Induct on the list of
remaining columns starting at j, with head index j and each subsequent
index one larger. For List.finRange 9 the indices are 0 through 8.
Hence Agree (p+9) (PairsEnd.endpoints h a w l v) Y.

Consequently the three endpoints at Leaf.first l = p+6 and its next
two indices are exactly those of Y. Substitute in LayerBudget.packet.
Apply packet.run, evalWithAnswerFn, LeafAnswer.node and extractLsb'
to obtain the T l equation in SignLogProducerJoin2752. The hypotheses
still need the physical bank reads and the creation suffixes. In
particular they never require the padded right endpoint to exist.
