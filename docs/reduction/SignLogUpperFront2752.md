# HT traversal by the unconsumed suffix of a discovery row

For the prediction in SignLogUpperPredict2752 work in
Alias29.U2752.LogHeap.Logical.Upper. The following relation uses the
full evaluated children, including elements beyond the last physical
read. Its last argument is the list of remaining matching pairs in
the current row. It never includes a later row.

```lean
structure Line (V : Type) where
  test : V → V → Bool
  left : List V
  right : List V

def Line.limit (q : Line V) := stopStep q.left q.right
def Line.past (q : Line V) := disc q.test q.left q.right
def Line.row (q : Line V) := newp q.test q.left q.right
def Line.allPairs (q : Line V) := q.past q.limit

def Front (q : Line V) (n t : ℕ) (rest : List (V × V)) : Prop :=
  t ≤ q.limit ∧ ∃ used, used.length = n ∧ q.past t = used ++ rest
```

The parameter n counts consumed matches, including a match waiting to be
hashed or offered. The charged half-step count t equals STEP with a zero
CUR, and STEP+1 with a nonzero CUR. While a child is returning and CUR is
still zero, the new row hasn't been charged yet.

## Three operations

* With zero CUR the rest is empty. If n is below the length of allPairs,
  t is strictly below limit. Equality would give n = allPairs.length.
  At an even step 2j this ensures j < left.length and j ≤ right.length.
  At an odd step 2j+1 it ensures j < right.length and j+1 ≤ left.length.
  Thus the requested child has a next element. This works for partially
  filled enlarged lists, including unequal child lengths.
* Charge that step when the child returns. Replace t by t+1 and the
  empty rest by row t, leaving used fixed. This is disc at successor.
  If the row has no remaining hit the physical advance increments STEP
  and zeros CUR. The charged count stays STEP+1 with empty rest.
* On a hit e with tail r replace used by used ++ [e] and rest by r.
  Since past t is a prefix of allPairs, allPairs[n]? = some e. Under
  n < cap, the next element of (allPairs.take cap).map f is f e.
  For a root demand of the form xs <+: (allPairs.drop n).map pack,
  xs = x :: ys implies x = pack e and
  ys <+: (allPairs.drop (n+1)).map pack.

## Placement on the logical heap

Associate one Line to each internal node, using the two child lists
and equality of their tags. At a nonroot node n is the record count,
plus one precisely at the active matched phase. In that phase remember
that the pair at index n−1 is the ordered pair of values at li,ri.
At the root n is existential, with the prefix demand above. At stopped
root retain the just consumed element, its link word and the tail demand
at the new n. Emitting the head restores seek with this tail. A nonempty
required list thus implies root demand before any running step.

At zero CUR, Front depends only on the node's own STEP and count.
At nonzero CUR define rest from the two child record lists. For an
ordinary row filter the remaining partner indices by tag and read out
ordered value pairs. At root use the matching bucket addresses after
the unique saved link. Each CUR update removes exactly the first hit.
Both lists are in increasing partner index order. On returning from a
child at zero CUR, Shape.drawn and Shape.partner give exactly the
prefix lengths above, including the new drawn element. Tag correctness
and newp_even_eq or newp_odd_eq identify the list with row STEP.

Keep strict demand at every nonroot node on the active ancestor path,
except the active child itself during resume. Strict demand means its
record count is below its evaluated list length. It implies room by the
capacity bound. It holds at the first tip and ancestors by positivity of
their old widths. Descending adds one demanded child by the first
operation and Shape.drawn. Appending may use the child's last element
but leaves the parent demand unchanged. Popping removes the exception.
Ancestors with a changed child list have zero CUR by Shape.path, so
their rest stays empty. All other inactive rows retain both children.
A hit changes the consumed count at exactly one node. Subsequent append
there converts the pending match into a record with the same count n.
No equality of child lengths or assumption that a full traversal
succeeds is used.
