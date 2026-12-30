# Middle requests from one realizing reading

Work in Nonce.Count.Vectors with L : Vectors. At a position in the
image of packed, recover p by position_inj and use precisely the
choice of L.success p from ReaderPhysicalVector2752. Define answer L
on a Ring by evaluating the hash of that reading at ringQuery. Use
zero outside the image or on failure. At a successful p the equation
for answer follows by rewriting the chosen position before reducing
the second choice.

For a unary source slot s use (L.lookup s).attach when 0 < s.degree.
For legal headers nextSlot gives that inequality. Every element of
lookup occurs as the source of the unary at degree s.degree - 1 by
Block.values and unaryAddress. Reconstruct the Ring with row, site
and predecessor degree, checking the three Fin bounds first. For
half addresses use the first child site divided by two at row zero,
degree seven. In both cases evaluate answer at the new operands.

For a binary request use the product of the two attached lists as a
finite search domain. Filter it by a witness in the chosen snapshot.
Specifically require the slots to be the two row-one degree-zero
children of half site 2*o.val + t.val for some owner o and sector
t with t.val < 2. Require a present rank i there whose readFill
has projectTriple of its left and right operands equal to the two
candidate labels, in order. This test excludes the spurious cross
pairs even if each operand was independently examined. The site and
owner are unique by division with remainder, and the chosen reading
is shared by both operands and the reply.

The resulting VectorReads has the following membership law, where
linkedPair is the witness test just described.

```lean
theorem binary_iff (L : Vectors) (s t : Slot)
    (x : {a : Lab // a ∈ L.lookup s}) (y : {a : Lab // a ∈ L.lookup t}) :
    (x,y) ∈ L.reads.binary s t ↔ L.linkedPair s t x.val y.val
```

Unfold the product and filter. The attached membership proofs
discharge both domain conditions. At active slots Nodup precludes
duplicate indices. The additional selection guard of Cache.pair is
satisfied for decoded children by chosenMem and Cache.live_iff.
These lists describe the chosen reading. Agreement of the reading
with another machine execution still needs a separate argument.
