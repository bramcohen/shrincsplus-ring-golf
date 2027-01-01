# An immutable view of the owner inventory

Fix the left ticket execution, height h, and permanent frame bases A.
At an occupied position (j,i), set b = A j + 32 i. The observable part
of the record consists of the two words at b and b+8, the two 32-bit
links at b+16 and b+20, and the 32-bit label at b+24. The 32-bit flag
at b+28 may change when another record is inserted.

Define Retains h A d c t s to mean d ≤ c pointwise and equality of
all these observations between t and s for every row from 1 through
2*h.count−1 and every ordinal less than d in that row. This relation
is reflexive. To compose two such proofs use the first count inequality
to apply the second observation equality to each old ordinal.

For an insertion predicate B d t j i on the post-insertion counts and
state, use the following invariant.

    Ledger h A B c s :=
      ∀ j, 1 ≤ j → j < 2*h.count → ∀ i < c j,
        ∃ d t, B d t j i ∧ Retains h A d c t s

With zero counts this is vacuous. At a transition preserving counts and
the whole record region, Layout.span places all four aligned words in
the region. Keeps.read32 gives the needed subwords. Compose the resulting
Retains with each old witness. At an append to j, use Apart on all other
rows, and Append.Prior on row j, dropping its flag conclusion. This gives
Retains to the incremented counts. Each new ordinal is either old, when
composition works again, or is exactly the old count at j. In that case
use the insertion proof at the new state and reflexivity. The same
argument works when an indexed write spans several intermediate states,
provided the old observations and fresh proof hold at commit.

For owner records B will store the actual matching or menu call,
including its fresh record observations. Both input children of a match
are already occupied at insertion. The existential snapshot makes the
same Retains proof available at the parent and both children. Cache
addresses in a tip require a separate argument about the menu region.
This lemma alone asserts no provenance for that region.
