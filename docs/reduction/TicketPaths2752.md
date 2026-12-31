# Relating two descents on one issued ticket

The comparison uses Receipt.At.shared in Uniform2752NonceReturnFields
at `bramcohen/astra-w22-nonce` `0254befc1` and ReturnedOffer.paidOrder
at `bramcohen/astra-w21-measure` `54313f539`. Both branches have the
same SignLogA5Typed2752, SignPathCursor and SignPathPointers definitions.
The statements below use the combined imports. Each receipt retains
its own message, launch state, hash, and earlier visits.

## Statement for the two payments

In the namespace and context of Uniform2752NonceReturnFields, open
the A5 namespace for PaidOrder.

```lean
theorem Receipt.At.orders (a : l.At s w m q z) (b : r.At s v n q y) :
    PaidOrder l.x ∧ PaidOrder r.x ∧ l.Shared r ∧
    l.x.rowIndex = r.x.rowIndex
```

Take l.offer.paidOrder and r.offer.paidOrder independently. Take
c = a.shared b. Unfold Paid.rowIndex on both sides and rewrite by
c.word and c.place. This proves the last equality by reflexivity.
In particular WinningOrder.present applies to each second projection
of PaidOrder. It gives success at each run's own stage zero. The
existential orders in WinningOrder need not be identified. They are
indexed by different masks, responses and owner starts.

## Synchronized descent with separate pointers

In the namespace and opens of SignPathPointers, take the relation R
to compare a left and a right entry at a given height. Its arguments
may refer to different physical slots.

```lean
theorem related_observed (k : Fin 4) (r : Nat) (s t : MachineState)
    (R : Nat → Word → Word → Prop)
    (first : R (top (owner k)) (s.getReg .x17) (t.getReg .x17))
    (second : R (top (owner k)) (s.getReg .x18) (t.getReg .x18))
    (down : ∀ j < top (owner k), ∀ a b, R (j+1) a b →
      R j (children s a).1 (children t b).1 ∧
      R j (children s a).2 (children t b).2) :
    ∀ j ≤ top (owner k),
      R j (chosen r j (observed k r s)) (chosen r j (observed k r t)) ∧
      R j (sibling r j (observed k r s)) (sibling r j (observed k r t))
```

Write H for top (owner k). Induct on H − j for j ≤ H.
At j = H the two observed pairs are the register pairs by observed_top.
At j < H use the first conclusion at j+1. Since H − (j+1) is one
smaller, down applies to the related chosen pointers. Rewrite the two
child pairs by observed_next at j to obtain componentwise R j for the
observed pairs. In either case unfold chosen and sibling and split
once on bit r j = 0. The two component proofs are used in order in
the zero case and in reverse order otherwise. The proof includes
height zero and makes no demand below it.

For two actual visits use c.place to identify the PathWire.profile
arguments, then the row equality to identify the bit arguments.
Unfold Paid.paths and apply related_observed at the two actual offer
states. For example R may assert membership in a pair of corresponding
live slots with equal field values. It suffices to prove down for
related parents in that relation. There is no requirement on entries
outside it. For chosen and sibling reads, a field equality implied by
R now follows by projecting at that height. The initial relation and
its child closure are physical obligations. Shared alone cannot
supply them. Even with identical row bits the top observed pairs are
the two register pairs, which can differ on arbitrary states.

When only place is shared, the row equation cannot be inferred by
the same rewrite. The low digest limb in ownerRow is an additional
argument. Comparisons for distinct digest words must either prove
the relevant bit tests coincide or compare the owner search before
the selected descent. This proof uses the common ticket only.
