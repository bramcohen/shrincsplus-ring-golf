# One path for the selected callback

This refines SignLogLinkedProducer2752 at the interface between the
handed steps and the four cuts. Use names from A5 and PathWire.Selected.

## Recover the same prior

For `f : Front x d w y u z a b`, `launch : Launch x d w` and
`ready : nextReady x d w .ht0 y u`, prove

```lean
∃ pr : PathWire.Prior x.p d z,
  pr.call2 = w ∧ pr.ring = z ∧ HeadTrail pr ∧
  ∀ l, PathWire.LowerSiblings x.p l (pr.pairs l) (pr.first l)
```

Unpack ready into its three handed steps. Their final endpoint z' is
forced. The last prefix and f.pre have identical input, stop and length
359. Evaluate both at zero extra fuel and project the state, obtaining
z' = z by observe_zero. Substitute before building pr. Take its calls
from w and the first two endpoints, its ring from z and its three
stages from those steps. The last span is reflexive. The three Handed
facts give HeadTrail with reflexive head preservation. Cases on the
lower layer give exactly the three LowerSiblings projections. This
avoids inferring source bounds for an arbitrary witness of f.trail.

## Move to the return

Write g for f.physicalOffer launch k roots reads dn hit, with
k : Held a b s t and return i. Put ps = observed (profile x.p) x.rowIndex s.
Compose Span z a from f.pair.first.storage, Span a s from k.left
(the entire path interval lies inside [0x70000,0x80000)), and Span s i
from g.done.path_span. Write e = (pr.move span).earlier. Then

```lean
∀ j v, e.Source x.rowIndex ps j v → HT3.value v.1 v.2 < 131 * 2^120
```

For the first disjunct use launch.siblings. For the middle use the
corresponding LowerSiblings above. Moving the prior only extends the
final frame. For the last use ownerNode_callback with the returned
trail from OwnerFinish.returned and g.links.separated g.pair, then
g.small. The observed pairs are from s throughout.

## Eliminate the universal path

For any e, r and ps define val j as HT3.value on the two words of
e.siblingAt r ps j. The bound at e.source_at gives small j. Define
fields j = Wire.pathField (profile p) j (val j) (small j).
For any Tail with the same return, row and observed pairs, apply
tail_sources to the return, e, bound and the transported zero pads.
At slot j obtain a source v and pathField equality. By source_eq,
e.siblingAt r ps j = v. Apply Fin.ext and substitute in pathQuotient.
Function extensionality now gives path = fields. Thus to prove Producer
it suffices to give one P and D and Cuts at g.ok.head.attach fields.
No uniqueness of the tree history or injectivity of path compression
is needed. This identifies the physical arguments of the cuts. The
linked creations must still establish the cuts themselves.
