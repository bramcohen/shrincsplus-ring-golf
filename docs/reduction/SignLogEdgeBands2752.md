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

This replaces 98 active comparisons of pairs of endpoints across the
threshold lists by 27. Keep the second conjunct under the width condition
and use the original profile in wireSlot. For example, HT0 and HT2
have different moduli at their first active slots even though their
thresholds agree. No transfer between their wire values is needed.

## The profile-specific list check

Use a separate list equation for each of the twelve pairs of layer and
profile. Write g for lowerGroup (lower l), s for (start k g).val and
n for width k g. Check s+n ≤ 36 and the equation

```lean
((Verifier.moduli k.val).drop s).take n =
  List.ofFn (fun j : Fin n => LogHeap.modulus l (edgeLo l k / 2^(j.val+2)))
```

All lists reduce at each fixed pair. For m < n, s+m is less than 36,
so reduction modulo 36 in wireSlot leaves s+m unchanged. Apply optional
lookup at m to the equation. On the left take preserves the element and
drop shifts the index by s. On the right ofFn gives some of the required
modulus. Applying getD with default zero gives the wire equality without
enumerating m in the outer proof. Both the offset and width remain those
of the original profile.

In the standalone arithmetic model with the same schedule and path moduli,
direct enumeration took 219 ms of type checking. Shared threshold checks
alone took 171 ms. Adding the twelve slice checks took 95 ms, or 93 ms
with the offset represented as Fin 36. These are isolated comparisons.
