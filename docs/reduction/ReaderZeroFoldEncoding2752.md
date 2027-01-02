# The zero folded packet is the canonical endpoint

For every index, looking up a node in a replicated zero list
with default zero yields zero. Induct on the length and split
the index at zero. `Fold.fromList` uses only those lookups and
a literal zero for padding, so `pairL` on the replicated list
is the zero pair.

At digit `c = 18 + l % 2 + j.val` the branch of `stepL` is
folded. The three operands of `wireFold` are all zero after
the pair identity. Use `A5.TopChain.oneBlock` to compare the
eight input words with the canonical chain packet. Word 0 has
the same chain header and final step in each encoding; the
three zero operands contribute no high bits. Word 1 is the
tree in both. Words 2 through 7 are zero. Thus

```lean
stepL l n i.val (18 + l % 2 + j.val) (stop l)
    (List.replicate (18 + l % 2 + j.val) 0) 0 =
  q_end l n i j
```

For a layer less than 4, a supported tree, and the given
leaf and digit indices, the bounds for the terminal step
hold by checking the four values of the layer. Substitute
the encoding identity into `allTrees_step_zero_mem` to
obtain the exact canonical occurrence. Applying the
conditional placement lemma with this occurrence gives
placement of every physical query on that walk whose class
is the endpoint class. The physical builder's stored-word
and trace membership assertions are still needed to use
this placement at a receipt.
