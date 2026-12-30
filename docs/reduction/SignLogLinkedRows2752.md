# Reading the selected ring from the creation table

Fix a, w and h. Put d = RingWalk.fields a w. Use two tables
A, M : Nat → Nat → Unary.Node with first index the row, second index
the number of unary calls still to execute. Keep both tables on rows
0 through 45. The entries at zero are the two finished children.
Define pair i by ordering A i 0 and M i 0 by Forward.direction
(Forward.route a) i, keeping A first on zero.

For a lane base b and a table R require

```lean
∀ j, j < n → R j = Unary.decode
  (h (Unary.query d.header (Unary.tag b j) (R (j+1)))) 131
```

Then Unary.ordinary h d.header b n (R n) = R 0. Induct on n,
restricting the bound at the successor and replacing the new input
by R n. In particular a zero digit uses the literal without a call.

* For each i ≤ 45 take M i at base otherBase a i and length
  Forward.value a i. Its start is d.mark i. This gives
  ordered h a d i (A i 0) = pair i.
* For i < 45 take A i at base ownBase a i and length Forward.rowCap i.
  Its start is Unary.decode (h (RingWalk.request a d i (pair (i+1)))) 131.
  The request carries the nonce only for i = 1. This gives
  parent h a d i (pair (i+1)) = A i 0.
* For A 45 the start is the answer to Unpack.initialQuery a w.guard.val
  decoded at radix 135 if Forward.value a 46 = 22, otherwise 131.
  Only the suffix uses ordinary, with base Unpack.lane a 0 and length
  Forward.value a 46 + 12. Hence guardResult = A 45 0.

Induct on i ≤ 45 for descend h a d i (A i 0) = pair 0.
At zero use the ordered result. At the successor use it at i+1
then the parent result at i and invoke induction. At 45 this gives
RingWalk.labels a w h = pair 0. Given Fits for both endpoints, encode
pair 0 at OwnerRoot.location a and OwnerRoot.site a. That payload
equals RootWords.payload by dependent congruence of the two encodings
(proof irrelevance for Fits). Applying OwnerRoot.request, h and
PathMerge.parent identifies the node X of SignLogProducerJoin2752.

The inputs are local creation equations and equalities at the guard
and mate cuts, including the two replaced menu fields. The argument
does not infer these equations from the sizes of the stored words.
