# Closing the initial target in eligibleRing

Paper audit of ReaderUpperAcross2752 sections 6–8 at 6abafc73e.
The proposed strengthening of the HT3 simulation suffices. Together
with [NonceFullPass2752](NonceFullPass2752.md) and
[NonceUpperAcross2752](NonceUpperAcross2752.md), it removes the
top target premise for distinct eligible keys. These are paper
claims. The strengthened postconditions still need Lean.

~~~lean
theorem eligibleCut {x y : Paid} {d w e f u : MachineState}
    {r : RawTable} {S : Loc → BitVec 256} {H : Hash} {p : Place}
    (lx : Launch x d w) (cx : RingCut x d w u) (ly : Launch y e f)
    (arr : Arrived y.t y.h f)
    (ex : Eligible r S H p x) (ey : Eligible r S H p y) :
    ∃ v, RingCut y e f v ∧ (result x .ht0).2.2 = (result y .ht0).2.2
~~~

Apply SignerHeap.answer_root to x.top. Keep the existential a and
its fullPass equation gx. The left side of gx is definitionally
pickedTrees x by inputLeaves in SignLogHT3HeapReturn2752. Hence
(fullPassAcross ex ey).symm.trans gx gives gy with that very a.
The place equality is ex.1.trans ey.1.symm. Apply targetAcross
to lx, ly, that equality and gx, gy, then eligibleRing. This
proof also supplies the common top sibling words and leaf nonce
for two retained payments. No choice from an image of the root
projection is made.

## Audit details

* In Top2752ScanRep the Slot projections give the two low words
  and both extracted 32-bit halves of word 16. For tipLR the left
  half is the entry index. For joinLR the halves are the natural
  addresses of the child slots. The ptr operation of SignSaveTopStep
  only zero-extends that extract, hence the equality of naturals
  suffices. Wf gives the frame range and Indexed the child bounds.
  In SignLogHT3HeapFirst.root_indexed the needed ix, p1, p2, t17
  and t18 survive until the picked branch. The setPC at exit does
  not alter any field of atPair.
* For the recovery proof, store_final gives each Node with the
  branch test 412 ≤ j used by pickH. At j < 412 the fuel must be
  positive by room. Both children stay below 824, and expanding
  pow_succ reduces the next room check to monotonicity of
  multiplication by 2^f. In rootPick the fuel is 9 for both
  initial slots. In State.offer the selected use entry has to be
  converted to its index in es by Kid.idx before applying atPickH.
  At final return Offer.finish already preserves memory and both
  root registers. The miss case of the implication is vacuous.
* In SignLogHT3SliceTrace the same Path has live, observed and
  trace fields. Thus using top_path and composing with arrival
  gives a LivePath without consuming a FixedSegment. Its ordinary
  and hash constructors both exclude 0x1010. The returnedPC
  argument in section 7 can therefore use the second prefix of
  dualTrace. Prefix.finish at common fuel compares the observed
  lengths at that same stop. The tighter 4118992405 leaves
  297102078 steps to the required 4416094483 bound.
* The common boot state here is per payment. Returned.boot
  supplies path to the first projection of bothRun with the same
  sk, m and h even if the two tree states differ. SavedPath copies
  the first two words for every slot and word 16 only at a leaf.
  This is enough. At an internal slot the copied links have been
  rebased, so the induction on i/2 must stay on the original
  atPair states. The recursive source equation in SignSaveTop
  uses precisely the parity bit for that step. Once values are
  identified, transport the two words, or the leaf half, separately
  through each boot and launch. SignHT3Carry.label reads the
  two sibling words and nonceValue reads the zero-extended first
  half of word 16 at the leaf. No equality of internal link words
  across keys is needed.
