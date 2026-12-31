# Reconstitute the Incomplete D1 rank words before validating them

Use two proposal decoders. The original nine exported lookup and query
equalities and their validity premises remain unchanged.

```lean
def rows (n w keys bank : Nat) : Nat :=
  (List.range n).foldr (fun i acc =>
    let k := (keys >>> (w*i)) % (2^w)
    ((bank >>> (192*k)) % (2^192)) + (acc <<< 192)) 0

def pairs (n a b word : Nat) : Nat :=
  (List.range n).foldr (fun i acc =>
    let v := word >>> ((a+b)*i)
    v % (2^a) + (((v >>> a) % (2^b)) <<< 96) + (acc <<< 128)) 0
```

A rank row has 16 masks of 12 bits. Deduplicate complete 192-bit rows
only. Write the identifier of each row at offset wi, using the least
width that fits all identifiers. A cache entry has the key at offset
96 and the answer below. Use a bits for answers and b for keys, where
a ≤ 96 and b ≤ 32 are the actual maxima in bits for this table. The
remainder and quotient extract the disjoint parts, including the top
row with no following entry. Induction from the end of each list
gives the same low-first packed word. Compare the entire result before
accepting the generator output. In Lean materialize proposals only and
check tableCheck or verify on the materialized number.

Replace repeated leaf numerals by splitting the actual validity goal
with auditJoin or verifyJoin. For a node of length n > 1 the low child
has length floor(n/2) and the high child receives the rest. Thus at
depth t all lengths are floor(N/2^t) or ceil(N/2^t), by induction
on t. Use four splits for rank 2, none for ranks 0 and 1. For cache
0,1,2 use 3,6,6. For amount 0,1,2 use 5,8,8. The smallest leaf is
at least four entries, so every internal strict length test succeeds.
For amount 1 exactly three prior length-eight leaves are split once
more. Each remaining leaf uses decide +kernel. The join lemmas compose
the equalities on the original split words. Query misses still evaluate
the exact fallback. No numerical coverage, distribution or μG change
is assumed. The joined proof may have different memory use.
