# Recover the three physical words at the capture degree

W21.185 at a6bb590de transcribes the common root lemma of
ReaderPhysicalCold2752 at a8a7db619 as used by NonceOwnerMenu2752.
For two fills at the same rank prove

~~~lean
theorem commonNode (a : AtRank q z o t m f) (b : AtRank g y o t m k)
    (same : ∀ d, vectorAt p z q o t d m = vectorAt p y g o t d m)
    (e : ℕ) (le : e ≤ 7) : f.node q e = k.node g e
~~~

Use atRankValue with the defining tables and tuples of vectorAt.
Take d = 7-e, apply wireLabel to same d and compose. The resulting
labels project the nodes at 7-(7-e) = e. Each node is Small by
smallWalk at length 7 with smallUnpack at start. Expand the
concatenation using toNat_append and shiftLeft_add_eq_or_of_lt
as in SignLogA5MenuSlots2752. Its upper bound forces hi.toNat < 2.
Apply limbs to the common projectTriple and use limbsUnique on
each nodeOf, then apply asTriple.
