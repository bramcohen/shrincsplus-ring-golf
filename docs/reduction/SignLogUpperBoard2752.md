# A per-frame traversal invariant

In Alias29.U2752.LogHeap.Logical.Upper, combine SignLogUpperFront2752
and SignLogUpperScan2752. Fix M : ℕ → List Label, consisting of full
child outputs at their heap indices. Define line l M j using agrees at
modulus l j and children M (2*j), M (2*j+1). Let indices t d r denote
the picks in the whole partner list r equal in tag to slot d (t/2).

## Local clauses

Use this relation for a join at j with consumed count n, STEP t, CUR cu,
drawn records d and partner records r. Here p = 2*j+(1-t%2).

```lean
def Track (l : Layer) (q : Line Label) (j n t : ℕ) (cu : BitVec 32)
    (d r : List Rec) : Prop :=
  let p := 2*j + (1 - t%2)
  if cu = 0 then Front q n t []
  else if j = 1 then
    ∃ pre i tail, indices t d r = pre ++ i :: tail ∧
      cu = (recAddr l p i + 28).truncate 32 ∧
      Front q n (t+1) (tail.map (candidate t d r))
  else Front q n (t+1) (partners t d r ((cu.toNat - (lists l p).toNat)/32))
```

Write counter H n pending j for n at j = 1, and for length of frame j
plus one if j = pending, plus zero otherwise. Board l M H n pending
requires H.veto false, the following data at each nonroot node j in range,
and Track at all joins with that counter.

* Its record count k is at most (M j).length.
* Shows at modulus l (j/2) relates its records to (M j).take k.

Also require Need M H a, meaning that each nonroot j on UpPath a has
k strictly below (M j).length. Use a = H.active except at resume where
a = H.active/2. The only nonzero pending index is H.active at matched.
Keep Demand (line l M 1) pack n xs where xs is the outstanding list.
At stopped the head has been charged, so use the tail and record the
partner index i, the link at CUR, and equality of the head with pack of
candidate at i. At matched store the allPairs lookup at k giving the
two labels read at li,ri.

## Preservation rules

1. A change of active index alone preserves Board by definition.
   At the initial tip n = pending = 0 and all the witnesses are empty.
   Positivity of the lists gives Need. When descending at a join, Need
   supplies room. At nonroot it bounds k by the number of pairs since
   the join list is obtained by take and map. At root use Demand.need.
   Thus Front.draw gives strict demand for the child, whose record count
   is t/2 by Shape.drawn. Use UpPath.child to extend Need.
2. A transition restating STEP and CUR at the active frame leaves
   records everywhere unchanged. At every other frame j the inputs to
   Track are unchanged, even when the active frame is a child of j.
   The new counter at j is unchanged since only the active frame can
   become pending or add a root offer. Need is preserved. It suffices
   to prove the new Track at the active frame.
3. A resume from the drawn child has CUR zero in its parent. Use the
   parent track and strict demand to charge its row. Shape.drawn
   includes the extra one and Shape.partner gives exactly t/2 + t%2.
   Thus partners_row rewrites the new row to the physical one.
   Nonzero CUR already has its row charged. For the root, mapping
   recAddr over indices gives rootChain by tagged_eq, so the recorded
   split and rootRest_row give exactly the remaining addresses.
   When the physical scan misses, the rest is empty and Front becomes
   the zero CUR clause at STEP t+1. When it hits, the remaining list is
   the tail. For the root extend pre by the old hit if there was one.
   For other frames curIdx_eq supplies the next index. Use Front.hit,
   with the new counter one larger, and remember its lookup in the
   matched case or Demand.emit in the stopped case.
4. An append is at an active nonroot node u. The new record count is
   k+1. At a join this was exactly the old counter, since u was pending.
   The node keeps STEP and CUR and both child lists. At a tip there is
   no local Track obligation. The only other Track whose child list
   may change is at u/2. Its CUR was zero by Shape.path and that clause
   ignores both child lists. All other tracks keep every argument.
   Shows is updated by the insertion lemmas, using the new element of M u,
   fresh by Nodup. Need at the parent follows by UpPath.of_parent and
   the strict inequality j ≤ u/2 < u there.
5. The callback leaves the logical heap and n unchanged with no pending
   index. Its new demand is exactly the saved tail demand. At root the
   nonroot path is empty. The logical invariant therefore restarts at
   seek without needing an assumption on later callbacks.
