# Reference schedule and physical source words

The two boundary lemmas for NonceBuilder2752 at 1ad5fd4d7 are
independent of the chain induction.

~~~lean
def Scheduled (r : RawTable) (H h : Hash) : Prop :=
  ∀ q, q ∈ queryList (mixed r H) (allTrees 0) →
    ∀ i, cls q = some i → h q = H q

theorem Builder.sourceResult {qs : List Query} (q : Builder h l s t qs)
    (hf : f < leaves l) :
    ∃ a b, ResultLeaf l h a b (seedWords s) (s.getReg .x11) (f/12) (f%12) ∧
      ∀ k, k < 9 → t.getMem (source f k) =
        b.getMem (LeafMark.triples (12*(f/12)+f%12) + BitVec.ofNat 64 (8*k))
~~~

For a reached trial use the Attached and Keeps fields of Fits and
the packet premise of Receipt.At.commonTop. In TopReplay.trueLeaf
replace firstTree by the given membership. UpperWalk.fixed and
recover with undoPlaced show that the installed chainPacket fixes
this q. Its class puts q in the bank and in the upper family.
The chain case of Presc now follows from this fixed point. Apply
upperRead. This yields Scheduled s.raw s.hash w.h and the independent
CoeffAt field of Fits is unchanged.

For sourceResult use the cut of Builder.result at the same group
and its seed and register preservation, then selectBatch. Apply
groupedAddress and compose the final word equation with the batch
word equation. This stops before replacing the physical word with
an input projection. The result holds for any valid leaf, without
constructing an Inputs value on invalid indices.
