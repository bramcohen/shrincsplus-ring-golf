# Assign local equations to the named HT model

Use SignLogUpperParts2752 for the subtree certificates. Write K for
a Kit from UpperModel. Numbering is used through the following relation
in Alias29.U2752.LogHeap.Logical.Upper.

```lean
def Models (l : Layer) (j : ℕ) {s : UpperModel.Shape} {dec : Ans → Label}
    (K : UpperModel.Kit s dec) (name : K.Port ↪ UpperModel.Atom) : Prop :=
  ∀ {Q : Type} (z : Q → Ans) (e : K.Port ↪ Q) (I : Inputs) (p : Place) (h : Hash),
    Loaded l I p →
    (∀ x, z (e x) = h ((name x).query (load I) (layerNumber l) p)) →
    AtTree l I h z j (K.build e).tree
```

This uses only the replies at the named ports. The left, right and site
names can be recovered by reduction if Named is reindexed by keeping run
and rewriting only the span proof. For equality of starts and lengths
use Named.reindex with the original run and bound. This preserves the
entire old embedding by equality elimination and makes combine and finish
reduce at an arbitrary index. The range and separation proofs stay intact.

## Tip

At a tip j establish j ≥ count l / 2, capacity equal to the tip length
n > 0, and the supplied site equal to leafIndex l j. Invert singleTip
or doubleTip on an evaluation to some ys. The outputs are Nodup and
given by List.ofFn, hence have length n. For TipAt the nonce is within
n by room. Its site equals the supplied site by Fin.ext. In the single
case (HT0), apply the port equality once. In a double case use it at
the first port, then at the second with the actual first reply. These
are tip_answer followed by tipDec, which uses the shorter decoder for
the double cases. A MatchAt at this j contradicts its join bound.
Part.tip now applies.

## Join

Fix heap index a = 2^d+j with d < height l and j < 2^d. Require
2 ≤ a < count l / 2. The child indices are 2^(d+1)+2j and
2^(d+1)+(2j+1). Use combine with h = height l−1−d and offset j.
Assume Models on both children. Restrict e first to the child sum,
then to each child. The corresponding name reductions give both
AtTree hypotheses. Restriction to the third summand gives the exact
reply at merge h j x y.

Invert the join evaluation by joinNode_evalPhys_eq_some. It gives
the child evaluations and a Nodup result of at least the old positive
capacity. Assume the new capacity equals capacity l a and the test
equals agrees at modulus l a. The upper bounds by capacity and the
length of allPairs are immediate from length of map and take. TipAt
contradicts the join bound. Given MatchAt, the desired record index
is below the cap by room, so getElem?_map and getElem?_take_of_lt
reduce the goal to the given allPairs lookup. Its pair is operands H i j
using valOf, so pair_query gives exactly the merge packet by reflexivity
of the two values. Apply the port equality and labelDec. This proves
Node at a. Apply Part.join using the two child Parts. The same proof
works when a child may be shorter than its new cap.

The square constructor uses modulus one, so agrees is constantly true.
Charged uses agreeAt of a positive modulus at most 512, so agrees_eq
identifies its test. Upgrade leaves the tree unchanged. These facts
permit a level-by-level proof without expanding the model's evaluation
under a recursive call.
