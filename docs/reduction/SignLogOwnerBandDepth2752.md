# Owner rows at a fixed heap depth

The proposed supporting lemma uses the original JoinHeaders.header and
Heap.rowModulus functions. In their namespaces the type is

```lean
theorem bandDepth {d m i b : Nat} {rs : List Row} {ms : List Nat}
    (size : rs.length = d+m+2) (off : i < b*2^d) :
    header rs b (b*2^d+i) = initialWord (m+1) + atByte (i*65536) ∧
      rowModulus ms b (b*2^d+i) = rowModulus ms b (b*2^d)
```

Induct on d with the base b and both lists free. At zero, i < b, so
both indices b+i and b are below 2b. The nonempty row list has tail
length m+1 and the index offset is exactly i. An empty modulus list
returns zero. Otherwise both lookups return its first element.
At a successor write b·2^(d+1) = (2b)·2^d. Both indices are at least
2b. Drop one row and recurse at 2b with the same offset. Drop one
modulus whenever available. This proves the formula without any
hypothesis that the modulus list is long enough.

In ownerBands take b = 1 and d = top − m. For the 16 active pairs
of profile and m (3, 4, 4, 5 levels) check the row list length and the
single leftmost rowKey against ownerMod. The offset is below 32 and m
below 5. Thus 1536 + 65536·i + 2^28·m fits in 40 bits and the header
is mergeHeader 6 0 i m. Apply the modulus identity under the truncation
and extension in rowKey. This reduces 136 index checks to 16 checks.
Compare the cost with direct enumeration before changing the proof.

A standalone model with the original recursions, short modulus lists and
dummy row payloads measured 107 ms of type checking for enumeration and
65 ms for the depth proof. Peak sampled process group memory was 417 MB
and 437 MB respectively. These are comparison measurements for the
isolated model. The project version uses the original row data.
