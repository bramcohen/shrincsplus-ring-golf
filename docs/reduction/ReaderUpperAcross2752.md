# Transporting a successful upper search across paid launches

Use namespace A5 and open Payment as in R9aPaymentChain2752.
References are at 113930c70 unless otherwise indicated. The top
target is a separate premise. In particular, having input zero
at ht2 does not identify the target in memory.

## 1. The fixed-key statement

~~~lean
theorem resultAcross {x y : Paid} {d w e f u v s r : MachineState} {l : Layer}
    (lx : Launch x d w) (ly : Launch y e f)
    (a : Entry x d w l (input x l) u s) (b : Entry y e f l (input y l) v r)
    (key : x.sk = y.sk) (place : x.p = y.p)
    (same : ∀ q, unpackWord q.2 0 ≠ 3 → x.h q = y.h q)
    (top : w.getMem 0x18f0 = f.getMem 0x18f0)
    (inc : input x l = input y l) (hit : (result x l).2.1 = true) :
    (result x l).2 = (result y l).2

theorem ringAcrossOfTarget {x y : Paid} {d w e f u : MachineState}
    (lx : Launch x d w) (cx : RingCut x d w u) (ly : Launch y e f)
    (arr : Arrived y.t y.h f) (key : x.sk = y.sk) (place : x.p = y.p)
    (same : ∀ q, unpackWord q.2 0 ≠ 3 → x.h q = y.h q)
    (top : w.getMem 0x18f0 = f.getMem 0x18f0) :
    ∃ v, RingCut y e f v ∧ (result x .ht0).2.2 = (result y .ht0).2.2
~~~

## 2. Comparing entries and builders

Construct CallSide l s r. For digit rewrite both req.fields at
(parent l).offset. As in Entry.modelSide, cases ht2, ht1, ht0 read
coords.row, slot, column respectively. Substitute place. For shiftedParent
rewrite req.fields at 4320 and packed_pos on both decoded coordinates.
The packed arguments are equal even before the common shift. For target
at ht2 substitute a.prior and b.prior and use top. At ht1 and ht0
exclude the first disjunct of each Entry.target. Compose the remaining
equations through inc, then apply BitVec.eq_of_toNat_eq since readTarget
is the natural value of this word. Both pads are zero by req.pad.
Rewrite both req.cursor and place for the last field.

Use a.commonBuild lx x.h and b.commonBuild ly **x.h**. Write I,J for
the two Inputs, t,z for the physical build ends, qs,us for the lists.
The two models of each side have exactly its own list. No assumption
about reaching a successful right stage enters either construction.

For q = 16,24 use req.extra q (.inl (.inr (.inl hq))) followed by
scan.carry.seed q hq on each side. By initial_inputs.key at 2,3 as
in NonceBuilderInputs2752 (astra-w22-nonce 920afefd8), these are the
64-bit extracts starting at 128,192 of the respective keys. Rewrite
key. The registers x11 are equal by Entry.physicalTree, place and
BitVec.eq_of_toNat_eq. Unpack each Builder.cut, transfer both words
through LowerFrames.Leaf.mem at 24 and 16 and x11 through kept, exactly
as in Entry.commonBuild. Apply SignLogA5Triples2752.agreement to the
two cuts for every f' < leaves l and k < 9. It gives

    t.getMem (source f' k) = z.getMem (source f' k).

Compose with the inverse left Shared.2.1 and forward right Shared.2.1
to obtain I.triple f' k = J.triple f' k. Both I.tree and J.tree have
the same natural value by commonBuild and place. For each right model
replace Shared l J by Shared l I, composing its first two fields with
these equalities in reverse and taking the bit bound directly from
the physical left Shared. The remaining ModelBuild fields do not
mention J. This only uses the active domain, at most 992 × 9 cells.

## 3. One search with four models

Use the physical left Builder.setupSeek, ready.caller and permit
from callbackAllowed, then together x.h with shape_zero, rfl,
links_zero, empty production and zeroArchive, as in
lowerReturnsOfRecords. Keep its common tag, list rs, heapAllowed
and models. Use ModelBuild.run twice for the left. For the right,
also run the physical right setupSeek using Shared reindexed as in
§2 and b.counts. CallSide.atSeek on the physical pair gives Side
from the left seek to the right. Precompose the models argument
to ModelBuild.run with this Side by transitivity of its five
equalities. Thus each right model supplies its own AtSeek and Caller
and composes its Side with this fixed one. All four models now have
ModelRun on x.h with I and the same tag. The lists are qs ++ rs on
the left and us ++ rs on the right. Each separate run retains the
bound j + 7000 ≤ CYCLE_LIMIT of ModelBuild.run, using
5523 + 721000000 + 7000 = 721012523 as in its proof. No costs add
across comparisons.

If tag is none, use the left base path and its FinishAt fields pc
and zero in Retry.base_zero, weakening 7000 to 4. This contradicts
(flag x l).mp hit. For some G use Won.shared of each base with itself
at its own baseAt. For the two chosen runs use Won.shared once at
x.p and rewrite place on the right Picked. Keep SameCells at x.p.
Apply ModelRun.selected to each. At base the row equality is reflexive
and cursor follows by cases l. At chosen the row follows by cases l
and the cursor is reflexive.

## 4. Changing the hash only on Selected

~~~lean
theorem selectedReplay {h g : Hash} {v t : MachineState} {l : Layer}
    {n : ℕ} {p q : Place} {a : Lower.Pairs} {qs : List Query}
    (sel : Selected h v l n p q t a qs) (eq : ∀ z ∈ qs, g z = h z) :
    Selected g v l n p q t a qs
~~~

Unpack prefixRun and use Issue.replay from SignLogTraceReplay2752
on both prefix witnesses. Retain j, its bound, back, hit and pathData
unchanged. For both right selections split membership in us ++ rs.
On us use the right commonBuild heapAllowed and on rs the left
together heapAllowed. In either case permitted.1 gives the exact
word inequality required by same. Reverse the answer equality.
This proves both selections at y.h, without transporting SelectedUpper
or a heap archive between hashes. Apply Payment.selectedAcross
(ReaderInstalledSelectedResult2752) with these and the two left
selections and SameCells. This proves resultAcross.

## 5. Extending the right chain

Unpack cx to its ht0 Chain and final HandedAt. Invert low and mid
to obtain the two earlier HandedAt and take all three left
search.entry witnesses. RingCut.facts supplies the two Earlier
flags and the final hit. Start the right chain with Chain.top arr.
At ht2 apply Payment.search ly to chain.facts.2.1. Use resultAcross
with inc reflexive, and project the first component to get the right
hit. Search.carry on this search and hit gives the handoff for mid.
Its target is definitionally input y .ht1. Projecting the second
component of resultAcross gives inc at ht1. Apply search at mid,
resultAcross at ht1 and Search.carry to construct low. Again the
second projection gives inc at ht0. Repeat search and resultAcross
there, use Search.carry to supply the final HandedAt, then package
low and this handoff into RingCut. The last second projection is
the required carry equality. This uses three right searches and
requires no success hypothesis on the right.

## 6. Retaining the selected top trees

The pair of root words loses the path when equal values have different
children. Retain the **Tree** pair produced by fullPass before taking
scanFull.pair. Use Top.Mem.SignerHeap, the opens of SignLogHT3HeapPath2752,
Top and Alias29.Images.FieldTree. Use the following recursive predicate,
with half from Top2752ScanRep and ptr from Signer.SaveTop.

~~~lean
def atTree (s : MachineState) (j : ℕ) (p : Word) : Tree → Prop
  | .low v k n =>
    j = k ∧ 412 ≤ j ∧ j < 824 ∧
    s.getMem p = nodeLo0 v ∧ s.getMem (p+8) = nodeLo1 v ∧
    half s (p+16) 0 = n
  | .up v k a b =>
    j = k ∧ 2 ≤ j ∧ j < 412 ∧
    s.getMem p = nodeLo0 v ∧ s.getMem (p+8) = nodeLo1 v ∧
    atTree s (2*j) (Signer.SaveTop.ptr (s.getMem (p+16)) 0) a ∧
    atTree s (2*j+1) (Signer.SaveTop.ptr (s.getMem (p+16)) 1) b

def atPair (s : MachineState) (a : Tree × Tree) : Prop :=
  atTree s 2 (s.getReg .x17) a.1 ∧ atTree s 3 (s.getReg .x18) a.2

theorem atPick {s : MachineState} {S : Shape} {z : St} {i : ℕ}
    (wf : Wf S) (rep : Rep s S z) (ix : Indexed S z) (hi : i < z.es.length) :
    atTree s S.top (slotAt S.top i) (pick S z i)

theorem atPickH {s : MachineState} {H : Heap} {j i f : ℕ}
    (store : Store s H) (links : Links H) (lo : 2 ≤ j) (hi : j < 824)
    (room : 412 ≤ j * 2^f) (valid : i < (H j).es.length) :
    atTree s j (slotAt j i) (pickH H f j i)
~~~

For atPick induct on S generalizing z and i. Incompatible constructors
are excluded by Rep. Put e = z.es[i]. Rewrite getD by hi, including
the one inside St.at'. At a tip the three memory equalities are
Node.slots i hi projected to lo, hi and left, since tipLR i e = (i,0).
At a join use the same first two projections. The other projections
give the two child addresses as naturals by joinLR. Convert each
to a Word equality by BitVec.eq_of_toNat_eq and zero extension of
the 32-bit extract, as in link_word of SignLogHT3HeapStore2752.
The Indexed bound at e gives PairOk, hence valid indices e.li and
e.ri. Use the two recursive hypotheses on the child Rep and Indexed
proofs, rewriting their tops by Wf.

For atPickH induct on f generalizing j and i. At zero room forces
a tip. At positive f split at 412. In either tip case Store at j
gives the same tipLR equations as above. Below 412 it gives joinLR,
and Links at e gives both child bounds. For either b < 2,
2 ≤ 2*j+b < 824 and (2*j+b)*2^f ≥ j*2^(f+1). Apply the two
induction hypotheses. In both theorems reindex the Slot only after
rewriting the actual list read. A default entry is never used.
Also atTree transfers along equality of memory by structural
induction, rewriting each ptr before descending. Consequently atPair
transfers given the same memory and the two register equalities.

### First pass and recovery

Strengthen SignLogHT3HeapFirst2752.Extra in its picked branch by
conjoining atPair t (a,c). In root_indexed after runFill keep ix
(HalfIndexed for y). The two retry branches have unchanged goals.
In the picked branch the rewrite d identifies both trees with
pick at the heads p.1 and p.2. Apply atPick with root_kids.wl,
h.left, ix.1, p1 and with root_kids.wr, h.right, ix.2.1, p2.
Rewrite the two tops to 2,3 using root_kids.tl,tr. The equations
t17 and t18 give the slotAt pointers. The final setPC changes
neither register nor memory. Specialize as in first_indexed.

Strengthen SignLogHT3HeapOffer2752.Offer and Exit with
∀ a, o = some a → atPair t a. For State.offer the miss is vacuous.
On success the head computed by first_head selects the two use
entries at the indices of pair.first. For each side rewrite getD
by its index bound and apply Kid.idx to the list membership of
that entry. This is a valid index into es. Apply atPickH with
store_final v.finished, v.links and f = 9 at 2 and 3, since
2 * 512 ≥ 412. Transfer along kept.mem and use the register
equations pair.left.trans (lay.left i hi) and the corresponding
right equation, as in selected. Finish with Offer.finish using
out.mem and out.regs at x17,x18. These are also exactly the
transfers needed for the first pass offer.

Use these strengthened results in SignLogHT3HeapWalk2752.root_exit,
recovery and walk. Project old fields anywhere an earlier result
is required. The first pass success now supplies both access and
atPair. The retry still supplies HalfIndexed to retry_start and
State.down already supplies Links. The postcondition alone changes.
There are no new machine steps, hash calls or retained signature bytes.

## 7. Identifying the actual saved path

~~~lean
theorem selectedTop (x : Paid) {a : Tree × Tree}
    (got : evalWithAnswerFn x.h (fullPass (inputLeaves x.h x.sk)) = some a) :
    ∃ t, LogCap.BootProof.Returned x.sk x.m x.h x.roots t ∧ atPair t a
~~~

Follow returned_path in SignLogHT3HeapPath2752 using
(signer_seek x.sk x.m x.h).arrival and strengthened walk with
top_blocks matched_blocks and top_call top_call_code. Use top_path
with code_length and Exit.pc, then append this path to the arrival.
The resulting Path has a LivePath, observed prefix and trace on
the concatenated lists. Exit now gives atPair by got. Exit.success
with x.top gives hit, pair, chosen and Front. For the length use
the following argument to avoid assuming a separate FixedSegment.

Induction on LivePath gives a Prefix at returnedPC. At refl use
Prefix.refl. At step or hash prepend Prefix.ordinary or Prefix.hash
using the constructor's inequality against 0x1010 and its instruction
data, rewriting n+1 as 1+n. If the length is n, take the length k
from pricedReturn in SignLogA5JointReturn2752. Apply dualTrace to
its firstCut prefix and take the returnedPC component. Both finish
at returnedPC by Exit.pc and the WalkReturn pc field respectively.
Prefix.finish at common fuel n+k and congrArg Prod.snd give n = k
as in agreementFromPrefix. Thus n ≤ 4118992405 ≤ 4416094483.
Use calls_root for the trace and top_of_front followed by
Returned.of_top_back as in SignLogHT3LeafReturned2752. This proves
selectedTop.

The original x.returned.trace only excludes the two later boot
stops. We do not infer equality of its tree state from those
prefixes. Instead use Returned.boot for each Returned. Both
BootFrame.path proofs have the very same second argument
(evalWithAnswerFn x.h (bothRun x.sk x.m)).1. For every i in
[2,824), apply saved at i on both and compose low and high
through this common state. This gives equality of the two words
at their respective SaveTop.source pointers. At i ≥ 412 compose
leaf too for +16. Use the same comparison through x.tree to
(lx.hit.saved x.scan.carry.path).saved i. Thus at the launch the
copied low and high words and the leaf nonce word equal the ones
read from the selectedTop witness.

## 8. Comparing the top targets

~~~lean
theorem targetAcross {x y : Paid} {d w e f : MachineState} {a : Tree × Tree}
    (lx : Launch x d w) (ly : Launch y e f) (place : x.p = y.p)
    (gx : evalWithAnswerFn x.h (fullPass (inputLeaves x.h x.sk)) = some a)
    (gy : evalWithAnswerFn y.h (fullPass (inputLeaves y.h y.sk)) = some a) :
    w.getMem 0x18f0 = f.getMem 0x18f0
~~~

Take the two selectedTop witnesses s,t. For every 2 ≤ i < 824
there exists a common subtree b with atTree on both sides at i
and the respective SaveTop.source pointers. By strong induction
at 2,3 use atPair. At i ≥ 4 recurse at i/2, which lies in [2,412).
The subtree cannot be low by the bound in atTree. Choose the left
child for even i and the right for odd i. The two pointer expressions
are exactly SaveTop.source by its defining recursive equation.
This proves the claim. Project low and high in either constructor,
and for i ≥ 412 project the nonce index by half as well.

Transport these two words to d,e by §7. Rewrite both launch.top.target
equations and place, use HT3.sibling_bounds at depth zero and unfold
HT3.label. At this sibling the two input words to HT3.value agree.
This proves targetAcross. The argument also gives equality of every
other saved HT3 sibling label and of HT3.nonceValue at the same
row, since HT3.leaf_bounds places its index in [412,824). It needs
no equality of secret keys once gx,gy are available.

For ringAcrossOfTarget of §1 the extra premise can now be dropped.
SignerHeap.answer_root x.top supplies gx. By qall_leaves_common and
LostBound.eval_eq_of_qall, same on common.1 and key give equal
inputLeaves. On the common triple list use scan_queries scan_common
and the same eval lemma for fullPass. This gives gy including the
actual selected trees, before any narrowing. Apply targetAcross and
then ringAcrossOfTarget. This establishes the fixed-key ringAcross
of ReaderLookupSupport2752. In the different-key application the
two fullPass hypotheses still have to come from the upper supplier.

## 9. Recovering the common accepted word

This supplies the selected field of AlignedUpper without asserting
that every witness in SelectedUpper returned the same word. Use
astra-w22-nonce 0273e681c and the opens in SignLogLowerReturnEnd2752.
Keep the query list attached to the synchronized suffix. In Traverse
use the following predicate and local lemma.

```lean
def LastAccepted (l : Layer) (h : Hash) (tag : Option Heap)
    (qs : List Query) (v : MachineState) : Prop :=
  match tag with
  | none => True
  | some _ => ∃ pre q u, qs = pre ++ [q] ∧ query (parent l) u = q ∧
      Completed (parent l) u v (h q) ∧ Back (parent l) v 1

theorem lastOfRoot {tag : Option Heap}
    (a : RootAction h l t u v j) (endAt : FinishAt h l I tag v) :
    LastAccepted l h tag (qs ++ [query (parent l) t]) v
```

For none use trivial. For some G extract won from endAt.1.
Use qs, query (parent l) t and u as witnesses. The query equality
is query_congr (parent l) a.same, in LogHeap.Logical as in
SignLogLowerReturnRoot2752. Split a.result, which is CallbackResult
at h (query (parent l) u). The status-four case gives register x10
zero, contradicting won.one. The other case gives Completed, whose
answer rewrites by the query equality. For Back use
won.pc.trans (link l).symm and won.one. Crucially the Completed
is about the actual input u of this root action. Using only the
existential in endAt.2 would lose the connection to the query list.

Replace both occurrences of FinishRun in Together by the conjunction
of that FinishRun with LastAccepted at the same tag, list and
terminal state. The proof of together in SignLogLowerReturnLoop2752
requires just these additions.

* In the inactive case pair both failures with trivial.
* In the done branch apply lastOfRoot to act and mine after mode,
  and to action and resp on the peer after mode. The existing rw
  by eq changes the singleton suffix of calls on the peer to that
  action's root query, which is exactly the list in lastOfRoot.
* In the more branch use each tail FinishRun in append as before.
  For LastAccepted split on the tail tag. On none use trivial.
  On some prepend calls to the existential pre and reassociate
  list append. The terminal state, callback input and answer do
  not change. On the peer do this after the existing rewrite by
  eq, using its own calls prefix. No bound or structural decrease
  is changed.

At a successful physical pair in NonceLowerCallback2752 use this
strengthened Together, retaining the joint list rs under the left
hash h. On the right use the peer at the physical seek, before
replaying under hash g. When tag = some G, eliminate both
LastAccepted proofs. Their root queries are equal by applying
List.getLast? to the two decompositions of rs and simplifying.
Call the common query q. It belongs to rs, so g q = h q by the
same suffix agreement used for Issue.replay. The right Completed
has no hash parameter other than the displayed word. Rewrite it
to g q if desired. Its Back and its input query equation are
unchanged. By hit_unique on each side, the terminal states used
here are the Search returns at the first states of the two
retained stages in ReaderLookupSupport2752 §8. Substitute those
equalities. Thus the very same h q supplies both selected fields.
Use the argument at ht2, ht1 and ht0, carrying forward the target
as in NonceUpperAcross2752. No replay of a whole selected archive
under the new hash occurs.

A record can store this answer if its successful traversal is the
reference side of the comparison. If the traversal is stored just
as a query list, require that it is the successful suffix list
used here, or prove equality to it. The proof identifies a word
at each synchronized pair. It does not give uniqueness among
unsynchronized searches from an abstract SelectedUpper proof.
For a fixed stored physical reference invoked in several comparisons
one can also use the following weaker consequence. Two Completed
proofs at the same successful terminal state with possibly different
answers give identical selectedDigit for every in-range j. Apply
Completed.output with selected_iff.mp back at the bounded index
on each side and compare the common Reveal.digit as in
AlignedUpper.digit. Therefore all cut indices agree, which is
sufficient for the numeric variant of §2 of ReaderLookupSupport2752
even without recovering a common full answer across comparisons.
