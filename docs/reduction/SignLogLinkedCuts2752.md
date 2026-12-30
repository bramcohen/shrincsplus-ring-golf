# From ordered creation edges to the path cuts

Continue with the actual vector o of SignLogActualSiblings2752.
Fix k and sig with sig.path = o.fields k. The following predicates
use raw ordered children and exact hash packets. They never inspect a
verifier return. Write

```lean
Label k o j x := x.toNat % 2^120 % Wire.pathMod k j =
  o.val j % 2^120 % Wire.pathMod k j
pairAt o j d x := Last.ordered d x (BitVec.ofNat 128 (o.val j))
```

At any such label the equal path field gives both
`recover (Wire.pathMod k j) (sig.path j).val x.toNat = o.val j`
and Sibling.Good by recover_pathField and matched. Thus either reader
uses pairAt. In particular a label alone without the actual field
identity would be insufficient.

## Two inductions

Define Fold h k o kind tree n j d b x z by recursion on n. At zero
require x = z. At n+1 require Label k o j x and Fold with n, j+1,
d shifted right once, b+1 and current node

```lean
PathMerge.parent (h (mkQuery 1 le_rfl
  (PathFold.words kind tree d b (pairAt o j d x))))
```

and the same endpoint z. Then
`(PathFold.eval h sig kind tree n j d b x).node = some z`.
Induct generalizing j,d,b,x. Zero is reflexive after substitution.
At a successor Good chooses the successful branch. Replace children by
pairAt inside query. Report.prepend preserves node, so apply induction.

Define Owner h k o tree n j d x z identically without b and replace
the query by

```lean
let p := pairAt o j d x
(PathMerge.circuit 6 0 tree (d.toNat / 2) j.val 0
  (p.1.setWidth 129) (p.2.setWidth 129)).query
```

Then `LoadedPath.climb h sig tree n j d x = z`. The successor step
just rewrites children and invokes induction. For ordered use n =
repeats k 0 and j = start k 0. One further Label at handoff k 0 and
z identifies the returned pair with pairAt at d shifted by n. No hash
is consumed at that handoff.

## Layer endpoints

For layer l start Fold at repeats k l.succ, start k l.succ, treeKind l,
tree, leafIndex l lf shifted once, height shallow k l + 1 and
TreeHead.result h k l lf tree x y. Its conclusion is definitionally the
value of PathFull.climb. For l = i.castSucc take one final Label at
handoff k i.succ and z. By PathLast.moduli the slot is split. Eliminate
the first disjunct of Good to get PathLast.low < 2^120. Unfold recover
on the split branch for PathLast.sibling = o.val j. Report.finish_iff
now yields some (pairAt o j (PathFull.direction k l lf) z) at lower.

At layer 3 use a distinct opposite node v with v.toNat < 131 * 2^120,
sig.top.val = v.toNat / 2^19 / (5 * 75723), token.val =
v.toNat / 2^19 / 5 % 75723 and z.toNat % 2^19 = v.toNat % 2^19.
Let pk be the evaluated root on Last.ordered at the terminal direction
with children z and v. Its residue mod 5 is pkSumOf z v by pkRootOf_nat
and commutativity in the reversed case. Last.recover gives candidate =
v.toNat. Substitute into calculated and use BitVec.ofNat_toNat, then
PathFull.accepts_iff.

These lemmas separate packet equality and linkage from reader execution.
They leave the signer-side obligations to identify the initial nodes,
draws, labels, addresses and the physical root, and to supply the
creation edges in order. They do not assume that membership in an
unordered bank links successive packets.
