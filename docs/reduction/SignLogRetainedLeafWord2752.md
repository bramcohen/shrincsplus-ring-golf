# A common retained leaf header for all four layers

This factors the header calculation in SignLogRetainedTriple2752
and SignLogRetainedTopTip2752. For P : Verifier.Leaf.Packet the exact
intermediate statement is

```lean
theorem retainedLeafWord (P : Packet) (small : P.leaf < 4096) :
    HT3.word (256 + P.layer.val * 2^12 + P.leaf * 2^16) |||
      (HT3.word P.nonce.val <<< (33 : Nat)) |||
      (HT3.word (PairWrite.high P.x) <<< (40 : Nat)) |||
      (HT3.word (PairWrite.high P.y) <<< (41 : Nat)) |||
      (HT3.word (PairWrite.high P.z) <<< (42 : Nat)) = P.input 0
```

For x < a and y < b, x + y*a < (y+1)*a ≤ b*a. First use
a = 2^12 and b = 4, then a = 2^16 and b = 4096. The base is
therefore below 2^28. Adding the nonce at offset 33 gives a value
below 2^36 because the nonce is less than eight. At each of offsets
40, 41 and 42, a flag less than two leaves a result below the next
power of two. Thus insertField applies four times with no truncation.
Distributing the mask expression (x + 2*y + 4*z) * 2^40 gives exactly
the last three additions. Packet.input_head and Packet.mask_eq now
give the equality.

For the lower layers rewrite tipBase and use the layer, leaf and
nonce equalities. TipAt.leaf_small gives the required bound. For the
top layer rewrite topBase, use layer 3 and the leaf equality, and
weaken the upper bound 412 to 4096.
