# Small proofs for the R2 packet specializations

This is an implementation refinement of R2Packets2752 after the
combined module hit its queue memory limit. The five statements keep
the same domains and conclusions.

For endpoint pairs factor ring and tip through Atom.query_inj with
explicit constructor arguments. Only use constructor injectivity on
an equality of atoms. There is no need to normalize packet bits here.

For Label pairs v, project the following four equalities.

```lean
theorem readMerge (h i p : Nat) (v : Label × Label) (k : Fin 4) :
    unpackWord (joinPacket h i p v.1.val v.2.val).2 (k.val + 2) = wire v k
```

Use query_word because k + 2 < 8. At offsets 2 and 4 the only
difference is an extra reduction modulo 2^64, erased by Nat.mod_mod
after taking toNat. Offsets 3 and 5 are definitionally equal. Apply
Orders.wire_injective to the equality of these four reads. This replaces
the arithmetic reconstruction by the existing theorem on the exact
same label domain.

For the atom comparison, the one-block constructor applied to arbitrary
words has payload BitVec.ofNat 512 of the eight-term sum by the
definition of packWords. Use congruence of the constructor on the sum
identity in join_match. For the high-bit example use congruence of
mkQuery on equality of the word functions, proved separately at each
of the six used slots and on the constant suffix. This isolates the
closed numeral calculations from the packet constructor.
