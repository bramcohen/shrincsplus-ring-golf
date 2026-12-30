# Assemble the catalog from evaluated subtrees

Continue SignLogUpperCatalog2752 in the same namespace. Work with raw
list values, not with an enumeration of physical heaps. Use the local
predicate Node l I h j ys left right with the following fields.

* ys is nonempty and Nodup and its length is at most capacity l j.
* At j below count l / 2 its length is at most the allPairs length
  for Line (agrees (modulus l j)) left right.
* For every H with active j a TipAt witness gives the Catalog.tip
  equation at ys. For a MatchAt witness and a lookup from this Line
  at the active record count, the Catalog.join equation holds at ys.

Only the last two items mention children, and at tips neither can
impose any condition on them since MatchAt.join excludes tips. Put

```lean
def Part (l : Layer) (I : Inputs) (h : Hash) (j : ℕ) (ys : List Label) : Prop :=
  ∃ M : ℕ → List Label, M j = ys ∧
    ∀ a, UpPath a j → a < count l → Node l I h a (M a) (M (2*a)) (M (2*a+1))
```

Here UpPath a j means that j is an ancestor of a, possibly a itself.
No other array elements are constrained. In particular Part only
quantifies over nodes present in this image.

## Splitting paths

If UpPath a j and a ≠ j, write a / 2^(k+1) = j. The quotient
a / 2^k is either 2j or 2j+1, so one child lies on the path.
Conversely a path to j extends to a path from either child of a,
by UpPath.of_parent. The two subtrees at 2j and 2j+1 are disjoint
for j positive. For if both lie on the path, the larger index is
at most a. Pass from a to a/2 using UpPath.child for each path,
writing a as 2*(a/2)+a%2. Neither path can end at a. Equality a=2j
contradicts 2j+1 ≤ a. Equality a=2j+1 forces 2j ≤ a/2 = j.
Induct on a, which decreases strictly at each such step.

## Joining arrays

At a tip j, strict descendants are at least 2j and therefore out of
range (count l is even). A constant array suffices. At an internal j
take arrays L and R for the two children. Use ys at j, L a where
UpPath a (2*j), and R a elsewhere. This agrees with L and R on their
respective subtrees by disjointness. At any descendant a in a child
subtree the new array agrees with that child array at a, 2a, 2a+1.
Hence all three arguments to Node agree. At j use Node on the two
given child outputs. This proves Part by induction from evaluated
child Parts, with no enumeration of descendants.

At the root use the same join of the two arrays, ignoring index one.
Every nonroot index has ancestor two or three by up_two. Thus Node
holds everywhere required by Catalog. The remaining buckets premise
is supplied by RootModel.not_ovf_prefix_bucket_le on those same lists.
RootModel.good_descendants supplies their evaluations and the prefix
order. With root modulus equal to rowMod and the color cast injective
below 128, this order is a prefix of the packed allPairs at index one.
In particular no padding of unequal lists is introduced.
