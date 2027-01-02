# Positive capacities in the last eleven header fields

In the namespace of SignLogOwnerIsolated2752 use

```lean
private theorem latePositive (k : Fin 4) (j : Fin 11) :
    0 < capacity k (133 + j.val)
```

Remove the salt and guard by the successor equation for list lookup.
The mark block is an ofFn list of length 131. Lookup on the right
of its append subtracts 131 from the remaining index 131 + j.
The residual list starts with eleven fixed entries, followed by the
profile-dependent path. Write those eleven entries as a list H. They
are the last tip, four leaf nonces, ring nonce, top and four leaves.
Reassociation here needs only reduction of the two lists of length
four. Since j is below the length of H, left lookup discards the path.
Check that every H[j] has positive capacity by finite decision on
Fin 11. This avoids 44 closed traversals of the mark block and keeps
the four profiles out of the finite check. The proof for earlier
indices uses mark_capacity as before.
