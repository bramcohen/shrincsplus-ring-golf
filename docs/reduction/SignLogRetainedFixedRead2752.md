# Fixed reads within one HT3 record

This refines the last step of SignLogRetainedTopFields2752.
The independent arithmetic lemma is

```lean
private theorem frameRead {j k : Nat} (hi : j < 824) (small : k < 64)
    (aligned : k % 4 = 0)
    (field : k = 12 ∨ k = 20 ∨ k = 32 ∨ k = 36 ∨ k = 40) :
    FixedRead (0x92000 + 64*j + k)
```

Write n for the displayed address. Its residue modulo 64 is k, by
removing the stride and the aligned base. Reduction modulo 4 therefore
gives zero since 4 divides 64. Monotonicity bounds n above by
0x92000 + 64*823 + 63 = 0x9edff, so n + 4 ≤ 2^24. The base gives the
lower bound. Each of the five residues is a permitted static field.
Specialize first at 12, 20 and 40 for the word reads, then at 32 and
36 for both halves of the header. The second half uses the definitional
equality (a + 32) + 4 = a + 36 for natural numbers. No lower bound on
the row is needed for this lemma.
