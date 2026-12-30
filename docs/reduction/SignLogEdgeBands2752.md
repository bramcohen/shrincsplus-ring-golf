# Shared threshold comparisons for lower rows

For LogHeap.Logical.Traverse.edgeCheck separate the two conjuncts.
The first admits the stronger statement

```lean
theorem edgeSafe (l : Layer) (k : Fin 4) (m : Fin 9) :
    band l (edgeLo l k / 2^(m.val+2)) (edgeHi l k / 2^(m.val+2)) = true
```

Both HT0 and HT2 have endpoints 512 and 1023 and identical threshold
lists. Compute the nine decisions for HT0 at profile zero and reuse them
by conversion. HT1 has endpoints 1024 and 1983 in the even profiles and
992 and 1023 in the odd profiles. Split on the parity test in edgeLo
and edgeHi. The pair of endpoints becomes the one for profile zero or
profile one respectively. Check each of these two representatives for
nine shifts. At the extra unused shift of the shorter list both endpoints
become zero, so the stronger threshold statement still holds.

This replaces 100 active comparisons of pairs of endpoints across the
threshold lists by 27. Keep the second conjunct under the width condition
and use the original profile in wireSlot. For example, HT0 and HT2
have different moduli at their first active slots even though their
thresholds agree. No transfer between their wire values is needed.
