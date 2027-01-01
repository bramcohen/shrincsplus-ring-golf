# A5r HT logical heap to nondraw packets

Work in Alias29.U2752.LogHeap.Logical.Upper, with UpperModel abbreviated
in prose as U. These are equalities at each individual tip or merge,
independent of the ledger and the order in which the calls are requested.
Define k by ht0 ↦ 0, ht1 ↦ 1, ht2 ↦ 2 and height by 9,10,9 respectively.

## Reply values

```lean
def value (r : Rec) := r.lo.toNat + 2^64 * r.hi.toNat

theorem pair_value (l : Layer) (H : Heap) (i j : ℕ) (v : BitVec 256)
    (m : ℕ) (flag : BitVec 32) :
    value (pairRec l H i j v m flag) = (OwnerModel.labelDec v).val

theorem tip_value (l : Layer) (v : BitVec 256) (lk lab flag : BitVec 32) :
    value (tipRec l v lk lab flag) =
      (if layerNumber l = 0 then (OwnerModel.labelDec v).val else (UpperModel.shortDec v).val)
```

For d = 55 or 56 the shift-left then logical-right extracts word one
modulo 2^d. The extra digit is word two modulo 131. Shift it left d
without wrapping since 131 times 2^56 is below 2^64. The bitwise union
with the middle fragment is addition because the latter is below 2^d.
After multiplying by 2^64 and adding the low word this gives precisely
the low 64+d bits plus the digit times 2^(64+d). Use d = 56 in pairRec
and ht0, and 55 at the other tips. Consequently equality of both limbs
implies equality of the modeled value. The converse follows from the
bound on the low limb. Payload equality therefore controls the twin test.

## Exact queries

For I : Inputs take a fixed U.Inputs by reading the triples at j.
The flags are words 2,5,8 with coefficients 1,2,4, reduced modulo 8.
The packed low payload concatenates words 0,1,3,4,6,7 in that order.
Even the arbitrary entries outside leaves l fit. On real tips the
bound on the three high words of SignLogA5Triples2752 (each less than two)
makes the flag reduction exact. Assume I.tree.toNat = upperDigits p
(layerNumber l).castSucc.

For an active tip j within the heap use LowerFrames.leaf_index and
leafIndex_lt to recover the actual index f and its range. With fewer
than eight prior records, n = H.top.recs.length fits the nonce field.
The header is first the tag, layer and f, below 2^33. Append n and
the high bits at 33,40,41,42 by disjoint bitwise unions. Together with
I.tree and six low words this is exactly the U.Atom.first f n query
by packWords_toNat expanded at eight words. Tip.tag clears the top
24 bits before adding 2048. This preserves n and replaces kind 1 by
9. The four answer words in the next packet rebuild the entire 256-bit
answer, so Tip.query is exactly U.Atom.again f n a. Thus tipAnswerH
uses the same answers as the one-call or two-call port model.

For an active internal j = 2^d + i with i < 2^d and d below height,
LowerFrames.position l j equals (2^d,height-1-d) as words. At j=1
this follows from position 0. Within a level the tested successor never
equals twice the first index until the last step to the next level.
Induct on d for the first position and on i within that level. Hence
the internal header contains i at offset 16 and height-1-d at offset 28.
The merge payload built from the two records is left.value plus 2^128
times right.value. For labels x,y equal to those values, pairQuery is
exactly the U.Atom.merge (height-1-d) i x y query.

All of these equalities refer to the projected program as well as any
other hash, by substitution. They do not alone supply the recursive
prefix invariant or establish an ordered execution.
