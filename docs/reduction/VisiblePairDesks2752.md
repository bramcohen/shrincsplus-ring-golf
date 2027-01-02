# RL-06. Pairwise consistency for paid desk responses

In ReaderService.VisibleDesk, keep the selector fib fixed.

```lean
def PairDesks : Prop :=
  ∀ i j, (C i).tag = (C j).tag → ∃ p : Desk sz,
    p.selector = fib (C i).tag ∧ (C i).Matches p ∧ (C j).Matches p

theorem pairDesks_iff : PairDesks C fib ↔ Tests C fib
theorem pairDesks_realizable : PairDesks C fib ↔ Realizable C fib bids
```

Include diagonal pairs. A global desk gives every pair by evaluation at
its common tag. Conversely each sign or padding equality is witnessed by
two requests. Their copies have equal tags. Use the shared desk of that
pair to equate the two outputs on their identical visible input. A frame
constraint follows from the diagonal pair and its specified selector.

For a word with the same visible input, write d for the available tape
value and y for the required answer. Each two demands have a common option
a with a.getD d = y on both, by using their pair's partialWord. If all
demands satisfy d = y, use none globally. Otherwise take one demand with
d ≠ y. For any other demand the common option with that fixed demand
must be some y. Hence every required answer equals y, so some y works
globally. This is precisely Compatible. In particular three inconsistent
demands cannot evade all pair tests. The argument also handles no demands.
Apply sufficient to obtain one desk family with any prescribed bids.

At C i = paidCopy d hb Q (xs i), paidPaths_iff now gives

```lean
theorem paidPaths_pair_iff :
    PaidPaths d hb Q xs fib bids ↔
      Nonempty I ∧ PairDesks (fun i => paidCopy d hb Q (xs i)) fib
```

Nonemptiness is essential here because PaidPaths asks for an eligible
index. This equivalence concerns response and path consistency. It does
not let a fee or a mark computed on an arbitrary pair's desk stand for
the corresponding quantity on the common desk.
