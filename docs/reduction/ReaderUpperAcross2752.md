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
