# The entire HT3 choice agrees for eligible payments

For the top premise of [eligibleRing](NonceUpperAcross2752.md), use
the declarations at 16bdc0301, Scheduled in NonceBuilder2752 and
Eligible in ReaderPhysicalEligible2752 at 3756a6acb. Use the opens
of TopReplay and A5. The comparison is before projection to the
two root values. This matters because different trees can have
equal root values.

~~~lean
def pickedTrees (x : Paid) :=
  evalWithAnswerFn x.h
    (Top.fullPass (Top.triples (evalWithAnswerFn x.h (Top.leaves x.sk))))

theorem eligiblePass {x : Paid} {r : RawTable} {S : Loc → BitVec 256}
    {H : Hash} {p : Place} (ex : Eligible r S H p x) :
    pickedTrees x = evalWithAnswerFn H (TopReplay.scan r H)

theorem fullPassAcross {x y : Paid} {r : RawTable} {S : Loc → BitVec 256}
    {H : Hash} {p : Place}
    (ex : Eligible r S H p x) (ey : Eligible r S H p y) :
    pickedTrees x = pickedTrees y
~~~

## Common leaf array

Apply [leavesEval](../../src/Uniform2752NonceTopLeaves.lean) with
the CoeffAt field of ex. To see that the result is also

    evalWithAnswerFn (mixed r H) (layerLeaves 0 3 0),

use [evalList](../../src/Uniform2752NonceTopTrace.lean) starting
on this reference side. For each q in the list, apply firstTree
to obtain reference membership for Scheduled. Split cls q.
If none, both mixed functions use rawRef r. If some k, the two
answers are H q and x.h q, equal by symmetry of Scheduled.
This proves the array comparison. Rewriting under Top.triples
gives precisely TopReplay.scan r H, by scanFull.run = fullPass
in [Top2752Recovery](../../src/Top2752Recovery.lean).

## Every scan query is public

Take an arbitrary triple list T. On Top.fullPass T apply
Top.scan_queries twice.

* [scan_common](../../src/SignLogStartupRoot2752.lean) gives
  QAll common. For each such q the second conjunct gives
  row2752 q = none. Hence Away z q for every z.
* For QAll Direct give the two ScanQueries fields as in
  [scanTags](../../src/Uniform2752NonceTopKind.lean). On either
  wireCircuit call, treeCircuit at kind 1 or 2 gives cls q = none
  by its second projection. The block count is one by definition.
  The tag field of Top.packHdr0_fields with TAG_CIRCUIT gives
  low byte zero for word zero. Unfold wireCircuit at block count
  one, rewrite query_word at index zero and use Physical.word_zero
  to get q.2.toNat % 256 = 0. Thus the second alternative in
  Direct holds.

Each QAll gives membership for the actual queryList at x.h by
the induction of treeList, replacing TreeCall with the predicate
in question. At a bind use the continuation hypothesis at x.h q,
including during recovery after an unsuccessful first pass.
Combining the conclusions gives PublicAt p q. Apply the last
clause of ex and evalList to compare the two evaluations of the
same scan. This proves eligiblePass including the none case.

Compose eligiblePass ex with the inverse of eligiblePass ey.
If the two boot witnesses identify some (a,b) and some (c,d)
respectively, apply Option.some.inj and the product projections.
Equality transports every extraction at the common top index,
including sibling labels, nonce and path data, provided both
physical extractions have been tied to the corresponding trees.
This last physical identification belongs to the HT3 walk proof.
