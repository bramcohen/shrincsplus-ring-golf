# Recover internal cache cuts from right heads

A paper extension of [CacheProjection](CacheProjection2752.md)
on d567274d44, also applicable to 4154bdc79. Keep the outer known
tree as written. The following rule concerns only the 41 tabs.

In Alias29.FastRows with Certified as in CacheProjection use

```lean
def firstIndex : Cache → Nat
  | .entry k _ => k.index
  | .fork _ l _ => firstIndex l

def pairC (l r : Certified) : Certified :=
  branchC (firstIndex r.val) l r

theorem pairC_left (l r : Certified) :
    firstIndex (pairC l r).val = firstIndex l.val

theorem pairC_exact (i : Nat) (l r : Certified) (hi : i = firstIndex r.val) :
    (pairC l r).val = Cache.fork i l.val r.val
```

For the first identity unfold the fork and take its left child.
For the second substitute i and reduce the projection. Start from
the list of certified leaves in their original order. A singleton is
itself. Split a longer list of n leaves after floor(n/2), build both
children recursively, then use pairC. Induction on n proves the first
index of the result equals the index of the first element. A second
induction recovers the original tree provided every split has that
size and every pivot equals the first index of its right subtree.
No inference of sortedness from Cache.valid is involved.

For the finite check read each original tab proof as a prefix tree.
At fromGrid and fromMark form an index by starting from zero and
one respectively and applying a ↦ a*r+v to the six arguments, with
r successively 11,5,5,7,7,7. At branch recursively read l and r.
Return the first index from l and the sum of the two lengths.
The pivot minus the first index from r has histogram {0 ↦ 937}.
The parent length and left length histogram is

| Parent | Left | Count |
|---:|---:|---:|
| 2 | 1 | 328 |
| 3 | 1 | 322 |
| 4 | 2 | 2 |
| 5 | 2 | 2 |
| 6 | 3 | 160 |
| 9 | 4 | 2 |
| 12 | 6 | 80 |
| 18 | 9 | 1 |
| 24 | 12 | 40 |

Generate one fixed-arity helper per parent length using the smaller
helpers. This avoids any recursion or list traversal in the tab
definitions other than firstIndex. A helper takes n certified arguments
and calls pairC on the two groups from the table. The 978 leaf
applications with one space each cost 26,092 B, compared with 41,596 B
for the explicit branchC terms. Budget 4,000 B to cover all helper
definitions, applications, indentation and projection checks. This
saves another 11,504 B over CacheProjection, conditional on reduction
costs at Alias29IntegerBase and Alias29ReadBlock. The total against
the 156,301 B base is 107,468 B. No pilot changes here.
