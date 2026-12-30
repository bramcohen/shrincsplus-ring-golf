# R1 piece D — child slots through the selected return

Review of [the proposed statement at 3015b148f](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3015b148fb36bf0020a41e1d47c21a265f515a74/docs/reduction/SignLogHeapChildSlots2752.md).
**Accept the predicate.** Two changes to the proof plan matter.
DetPhases.run exports the last realization only. Reconstruct the
intermediate ones by rule induction. A resume also executes the
parent row after popping. Prove preservation for rowNext and
rootNext on an arbitrary input heap before using them on popped.
The declarations below are proposed types for transcription on
that snapshot. They have no build claim.

## 1. Logical invariant

Use the opens of SignLogHeapOfferSync2752 and import
SignLogHeapResumeSeek2752 and SignLogReturnReports2752. Use
LowerFrames.count explicitly to avoid the callback count.
Use ChildSlots as the implementation of Links in
[SignLogHeapBounded §4](SignLogHeapBounded2752.md). The two
formulations are equivalent on realized heaps by §3.

```lean
namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Signer.Scan.Attached (Layer lower)
open Signer.Scan.Attached.Route (row depth Picked)
open Signer.Scan.Attached.Route.LowerCall (Trail)
open Uniform2752.Digest (Place)
open SignerLog.Scan.TargetStages.Retry (SameCells)

def ChildSlots (l : Layer) (H : Heap) : Prop :=
  ∀ a, 2 ≤ a → a < LowerFrames.count l / 2 →
    ∀ k (hk : k < (H.frame a).recs.length),
      ∃ i j, i < (H.frame (2*a)).recs.length ∧
        j < (H.frame (2*a+1)).recs.length ∧
        ((H.frame a).recs.get ⟨k,hk⟩).left =
          (recAddr l (2*a) i).truncate 32 ∧
        ((H.frame a).recs.get ⟨k,hk⟩).right =
          (recAddr l (2*a+1) j).truncate 32

def Slot (l : Layer) (H : Heap) (j : ℕ) (a : Word) : Prop :=
  2 ≤ j ∧ j < LowerFrames.count l ∧
    ∃ i < (H.frame j).recs.length, a = recAddr l j i

def points (l : Layer) (H : Heap) (a : ℕ) (r : Rec) : Prop :=
  ∃ i j, i < (H.frame (2*a)).recs.length ∧
    j < (H.frame (2*a+1)).recs.length ∧
    r.left = (recAddr l (2*a) i).truncate 32 ∧
    r.right = (recAddr l (2*a+1) j).truncate 32

def extendGoal : Prop :=
  ∀ (l : Layer) (H G : Heap), ChildSlots l H →
    (∀ a, (H.frame a).recs.length ≤ (G.frame a).recs.length) →
    (∀ a, 2 ≤ a → a < LowerFrames.count l / 2 →
      ∀ r ∈ (G.frame a).recs,
      (∃ q ∈ (H.frame a).recs, r.left = q.left ∧ r.right = q.right) ∨
        points l H a r) →
    ChildSlots l G

def stepGoal : Prop :=
  ∀ (l : Layer) (I : Inputs) (h : Hash) (c : Traverse.Config)
    (t : MachineState),
    Traverse.PhaseReal l I (RootHit l I) c t → ChildSlots l c.H →
    ChildSlots l (Traverse.succ l I h c).H
```

For extend use List.mem_iff_get to convert the old member q to
an index and apply ChildSlots. Rewrite both projections. In both
arms use transitivity of strict and weak inequalities to retain
the two indices in G. H₀ is immediate by no member of [].

## 2. Preservation and the induction over a search

Prove these helpers before stepGoal.

* **sameLists** takes ∀ a, (G.frame a).recs = (H.frame a).recs.
  Use extend with the left arm and q=r. It handles descend,
  popped, restate, advanced, cursored and the identity.
* **rowKeep** and **rootKeep** return ChildSlots on the H field
  of rowNext l H c L and rootNext l H L respectively. Split on
  firstHit or head? and use sameLists on both branches. There
  are no range premises for these two helpers. Apply them at
  H for .row and at H.popped after sameLists for .resume.
* **setKeep** for f = Rec.flagged or fun q => q.linked w says
  every member of rs.set i (f (rs.getD i defaultRec)) has an
  old member with the same left and right. Split i<rs.length.
  In bounds choose index k of the new member, then split k=i,
  using the old i when equal and the old k otherwise. Out of
  bounds set is identity. Length is unchanged. This covers
  matchedFrame, appendedFrame and tipFrame. No bucket ordering
  claim is required.
* **insertKeep** splits a=H.active in extend. For an unaffected
  frame use q=r. In the updated list use List.mem_append.
  For the old prefix use setKeep or identity. For a singleton
  pairRec take i=li and j=ri and MatchAt.hli and hri with
  H.lc = 2*H.active. Both projected equalities are definitional,
  independently of the twin flag or bucket links. At .tip,
  obtain TipAt by TipAt.of_case from PhaseReal, then TipAt.tip contradicts the internal-frame bound for the
  updated frame. Its length still grows, which matters for
  references from the parent. In matchedNext take the matched,
  appended and failed branches separately. The failure is the
  identity. Seek and stopped use sameLists.

For propagation fix P = detPhases (books_true l) with Offer =
RootHit l I and the identity offer implication. Put cᵢ =
(P.next^[i] c). From P.Real c s, ChildSlots l c.H and
∀ i<n, ¬ P.Done cᵢ, prove

    ∀ i ≤ n, ChildSlots l cᵢ.H ∧ ∃ t, P.Real cᵢ t.

Induct on i. At i+1 take the preceding t and project PhaseReal
from its RealS. Use stepGoal for the heap and P.rule cᵢ t for
the new realization, then Function.iterate_succ_apply'.
The strict inequality is used only at i. Take n and minimality
from P.run, and project the heap property at n. This does not
identify the intermediate physical witnesses with those of any
independently constructed prefix. It need not do so since
ChildSlots depends only on cₙ.H. For a resume use again_seek
with its actual Same, Again and saved tree equation. The new
AtSeek has that very H. Retain RootHit.shape as well.

## 3. Recover the trail from allocated slots

```lean
def orientedGoal : Prop :=
  ∀ l I H t, RootHit l I H t →
    Slot l H 2 (t.getReg .x17) ∧ Slot l H 3 (t.getReg .x18)

def childrenGoal : Prop :=
  ∀ l I H t j a, Realizes l I H t → ChildSlots l H →
    Slot l H j a → j < LowerFrames.count l / 2 →
    Slot l H (2*j) (Lower.children t a).1 ∧
    Slot l H (2*j+1) (Lower.children t a).2

def trailGoal : Prop :=
  ∀ l I H t, RootHit l I H t → ChildSlots l H →
    ∀ p : Place, ∃ pairs, Trail p l pairs t
```

Refine the proof of RootHit.slots **before** it hides the frame
indices. Use tagged_mem for the partner and Shape.drawn for
the supplier. STEP even has dr=2 and pa=3. STEP odd has pa=2
and dr=3. The register swap therefore always leaves x17 at 2
and x18 at 3. RootHit.slots as exported lacks these equalities.

For childrenGoal obtain the index of a and the two child indices
from ChildSlots. Use Realizes.recs and RecAt.left and right at a.
By entry_rec with Realizes.room the address is 8-aligned. The
getWord32 reads at +16 and +20 extract halves 0 and 1 of the
same doubleword at +16. Undo truncation at each child using
entry_rec, whose upper bound is below 2^32. This also gives
ChildSlots → Links. Conversely truncate each witness of Links
back to 32 bits. All allocated slots satisfy Lower.Cell and
the 0xc0000 lower bound directly by Entry.

For a fixed p put D=depth p l, R=Lower.route (lower l) (row p l),
f(j)=(2^(D+1)+R)/2^j. At j≤D the parent is f(j+1) and the
selected child is f(j), since f(D+1)=1 and f(j)=2f(j+1)+bitⱼ
with bitⱼ=(R/2^j)%2. The test Lower.bit = 0 uses the same
Boolean. Its nonzero word is **2^j**, so convert to a bit
before using this arithmetic. The internal-frame check reduces
to f(1)<count l/2. HT0 and HT2 have f(1)≤511. Long HT1 has
f(1)≤991. Short HT1 has 496≤f(1)≤511 with R=row−480.

Define B(0)=(x17,x18) and B(i+1)=Lower.children t at the
member of B(i) selected by bit at D−i. Set pairs(j)=B(D−j).
Induct on i≤D using orientedGoal then childrenGoal. At j=D−i
the two addresses are slots of 2f(j+1) and 2f(j+1)+1. The
chosen slot has index f(j). This proves both Cell fields and
lists. Lower.Trail.next follows by unfolding B. There is no
access to children of the level-zero slot. The result supplies
Outcome.stop even if the count is zero, without using ¬Veto.

## 4. Return states and the opposite-tip use

Do not require Realizes at a successful return. The ports have
changed. Keep just this projection from the hit to each observation.

```lean
def View (t v : MachineState) : Prop :=
  v.getReg .x17 = t.getReg .x17 ∧ v.getReg .x18 = t.getReg .x18 ∧
  ∀ a, High a → v.getMem a = t.getMem a

def wordsGoal : Prop :=
  ∀ l I J H t u v w j a, Realizes l I H t → Realizes l J H u →
    View t v → View u w → Slot l H j a →
    v.getMem a = w.getMem a ∧
    v.getMem (a+8) = w.getMem (a+8) ∧
    v.getMem (a+16) = w.getMem (a+16)

def sameCellsGoal : Prop :=
  ∀ l I J H t u v w, RootHit l I H t → RootHit l J H u →
    ChildSlots l H → View t v → View u w →
    ∀ (p : Place) a, Picked p l a v → SameCells l p v w a

def oppGoal : Prop :=
  ∀ l I J H t u v w, RootHit l I H t → RootHit l J H u →
    ChildSlots l H → View t v → View u w →
    ∀ p : Place, ∃ a, Trail p l a v ∧ Trail p l a w ∧
      SameCells l p v w a ∧
      Lower.label (lower l) (row p l) a v =
        Lower.label (lower l) (row p l) a w
end Alias29.U2752.LogHeap.Logical
```

1. At the jump use Same. Across a successful callback use
   Completed.toDone.snapshot projected by Snapshot.left and
   Snapshot.right, and Done.frame with high_away. Compose these
   equalities. This proves View on each side. The children
   registers in Callback.Children alone would not imply View.
2. For wordsGoal use rec_high at offsets 0, 8 and 16, rewriting
   through both views. The first two equalities are rec_words.
   For +16, apply Realizes.recs on the two sides at **one**
   index. The two RecAt.left projections give equality of low
   halves, the two RecAt.right projections equality of high
   halves by alignment as in §3. Reassemble by BitVec.ext,
   splitting the index at 32. The +24 word may carry a flag or
   a bucket link and is never used for the descent.
3. For oppGoal use the common root pair by Traverse.RootHit.same.
   Construct B from the first hit as in §3. Every selected
   internal slot is High at +16, so its children in v agree
   with those in t. By wordsGoal the same children are read in w.
   Thus one and the same a satisfies both trails. The link field
   of SameCells is the +16 equality at each of these slots.
   At level zero use the **sibling** slot and the first two
   equalities of wordsGoal. They give SameCells.lo and hi.
   Unfold Lower.label to finish. The raw words also give equality
   of the two-word concatenation by congruence, without relying
   on injectivity of any reduced label.
4. For sameCellsGoal fix an arbitrary Picked witness b.
   Show b j = a j for j ≤ D by induction on D−j. At D use
   b.left and b.right and the trail root equalities. At the
   successor rewrite the chosen pointer by equality one level
   higher, then use b.trail.next and the first trail's next
   in v. Rewrite the three memory obligations through this
   bounded equality. Do not assert b=a as functions on all
   naturals. This supplies precisely the quantified premise of
   Retry.same_target and reports_of_returns.

For [ReaderRowsLog §3](ReaderRowsLog2752.md), choose p for each
leaf index separately by filling the coordinate read by row
and setting the others to zero. The proof of oppGoal needs no
digit output for the counterfactual paths. Apply function
extensionality to their opposite-tip words. The common heap is
supplied by the synchronized search and offer induction under
the glued answers, not by ChildSlots. Semantic correctness of
the hash replies and the provenance of a tip nonce are separate
claims. In particular no assertion that an arbitrary occupied
tip came from a particular leaf builder follows from ChildSlots.
