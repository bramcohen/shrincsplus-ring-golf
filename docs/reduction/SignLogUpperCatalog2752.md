# Closing the prediction step with local list equations

Use the board of SignLogUpperBoard2752. Fix M : ℕ → List Label,
the full evaluated list at each nonroot node. In the same namespace
the local interface can avoid quantifying over histories.

```lean
structure Catalog (l : Layer) (I : Inputs) (h : Hash) (M : ℕ → List Label)
    : Prop extends Sizes l M where
  distinct : ∀ j, 2 ≤ j → j < count l → (M j).Nodup
  buckets : ∀ j, j = 2 ∨ j = 3 → ∀ k,
    Bounded (LogHeap.modulus l (j/2)) ((M j).take k)
  tip : ∀ H s, TipAt l I H s →
    (M H.active)[H.top.recs.length]? = some (tipDec l (tipAnswerH l I h H))
  join : ∀ H s i j, MatchAt l I H s i j →
    (line l M H.active).allPairs[H.top.recs.length]? = some (operands H i j) →
    (M H.active)[H.top.recs.length]? = some (OwnerModel.labelDec (h (pairQuery l I H i j)))
```

Here Sizes requires positive lengths bounded by capacity, and at internal
nonroot nodes by the length of allPairs. Tip is supplied by evaluating
the nonce at the indicated position. For join the model equation takes
capacity many pairs then maps the merge. MatchAt.room makes the take
transparent at the selected index. Thus join follows by getElem?_map
and pair_query and does not require the physical operands to match the
model elsewhere in the heap. In particular a match beyond capacity is
never needed.

For either instruction let k be H.top.recs.length. An equality
(M H.active)[k]? = some x implies k is in bounds, x is absent from
take k by distinct, and take (k+1) equals take k followed by x.
For a tip use Shows.tip to eliminate firstTwin, then obtain Grow from
tipFrame with none. For a match at index at least four use Shows.merge
and matchedFrame with none. At indices two and three use buckets at
k+1 and Shows.child. This establishes Fresh and gives Grow using
appended_len even if the link to the new record changed. Board.grow
and Grow.need therefore give Running with the path starting at the
parent. This is the resume clause. The root list has not changed.

Combining these rules with Walk.seek, Walk.row and Walk.resume proves
Predicts.step by cases on the phase. Walk.at_root is Predicts.root.
For emit the outstanding physical condition is exactly

```lean
∀ H t i, RootHit l I H t → Preserved o t →
  i < (H.frame (H.pa 1)).recs.length →
  (H.frame 1).cur = (recAddr l (H.pa 1) i + 28).truncate 32 →
  h (query (parent l) t) = f (pack (rootPair H i))
```

Walk.emit supplies all of its inputs, the nonveto bit and the resumed
tail. Given this condition and a prefix of the packed root discoveries,
Walk.initial supplies the initial predicate for orderedAfter_of_predicts.
No local list equation refers to a callback, previous attempt or
eventual execution outcome.
