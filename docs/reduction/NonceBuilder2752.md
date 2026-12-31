# Comparing lower builder outputs across keys

Section 5.7.2. Use the definitions on bramcohen/astra-w22-nonce
at 16bdc0301. The physical induction below is for the three lower
layers. HT3 is handled separately by TopReplay.trueLeaf. The argument
is conditional on the two **actual** builder inputs being linked to
the same tree and their own key seeds. It does not require the two
seeds, digest words, payment indices or work buffers to be equal.

## Statement at the supplier boundary

Work in the A5 namespace of
[Builder.result](../../src/SignLogRetainedBatch2752.lean), opening
TopReplay, PlaceLayers and UpperWalk as in the nonce sources. Use
r for the common raw table and H for the ordinary hash. Define

~~~lean
def Scheduled (r : RawTable) (H h : Hash) : Prop :=
  ∀ q, q ∈ queryList (mixed r H) (allTrees 0) →
    ∀ i, cls q = some i → h q = H q

theorem builderAcross {l : Layer} {s t u v : MachineState}
    {h g H : Hash} {qs rs : List Query} {r : RawTable}
    {sk tk : SecretKey}
    (a : Builder h l s t qs) (b : Builder g l u v rs)
    (sa : seedWords s = seed128 sk) (sb : seedWords u = seed128 tk)
    (tree : s.getReg .x11 = u.getReg .x11)
    (bound : (s.getReg .x11).toNat < treesL (LowerLeaf.layer l))
    (co : CoeffAt sk r h) (co' : CoeffAt tk r g)
    (ha : Scheduled r H h) (hb : Scheduled r H g) :
    ∀ f, f < leaves l → ∀ k, k < 9 →
      t.getMem (source f k) = v.getMem (source f k)
~~~

The index 0 in allTrees is the reference secret. No condition is
placed on a classified query absent from this list.

## Scheduled at the actual member

Fix t before quantifying over either Fits witness in SupplierEvidence.
Unfold returnSource, scanRows, sourceRows and MenuSource.build.
The ordinary table is H = ordinaryHash t and the raw table is r from
memberRaw (equivalently the raw projection in poolInput). The cache
installation must preserve the chainPacket field of the updated
input. Check that projection by unfolding Cache.install. Neither
compiled, SignedRow.menu nor Signing.menu changes that field.
Consequently the packet function is (UpperWalk.undo r H D).packet
with the bank inclusion proof. This identity is needed for the
specific construction. It need not hold for an abstract Source.

Take the Attached and Keeps witnesses from Fits. Apply UpperWalk.recover
and undoPlaced as in [trueLeaf](../../src/Uniform2752NonceTopTrace.lean).
They give chainPacket = UpperWalk.packet 0 (mixed r H).
For q in the stated list and cls q = some i, UpperWalk.fixed now
gives chainPacket q = q. The classification implies both bank
membership by UpperWalk.bank and UpperWalk.step, and membership of
the upper family by Physical.mem_upper. The chain branch of UData.Presc
reduces to the packet equality just obtained. Thus upperRead gives
h q = H q. This works separately for each Fits witness and proves
both Scheduled inputs. The two CoeffAt inputs are direct projections
of Fits.

## Reference run and bounds

Write l' = LowerLeaf.layer l, t' for the tree word's natural value,
f for the chosen leaf, g₀ = f/12 and i = f%12. The finite geometry is

| layer | leaves | groups | last group | chains | rounds per chain | queries per leaf excluding refresh |
|---|---|---|---|---|---|---|
| ht0 | 512 | 43 | 8 | 21 | 53 | 1113 |
| ht1 | 992 | 83 | 8 | 22 | 42 | 924 |
| ht2 | 512 | 43 | 8 | 21 | 53 | 1113 |

These follow by the three cases of LowerLeaf.count, width and plain.
Here tree indices are bounded by treesL, including the larger padded
domain for layer zero. Each group has m = min 12 (htN l' − 12 g₀)
leaves, m+1 calls and 2m+1 digits. Thus i < m, the group index is
below nGrps and each polynomial uses at most 25 coefficients.

Use the actual evaluation of allTrees 0 on mixed r H as the reference.
The chosen tree occurs by induction on the remaining treeSeq count.
For the chosen leaf use walkL in the same way. At the group start
refreshL fetches the m+1 words of scatter r in order. For each j
construct the address exactly as in UpperWalk.coeffQuery using
treeBound. Its PRF tag has cls none, so rawAt and mix give this
word at the zero seed. Unfold seqM by induction on its length with
the starting j generalized. At the other leaves of this group,
refreshL is pure and the quotient by 12 stays g₀. Therefore the
coefficient list is coefsOf (2m+1) (joinAns replies), where replies
is this list of scatter words.

In this leaf write E for the ordered list of completed endpoints.
At chain d the reference starts at X = startOf co f d. Each turn k
asks stepL l' t' f d k E X, then replaces X by chainNodeOf of the
answer. At k = rounds l append X to E. These claims follow by
unfolding chainsLs and chainL. In particular the last element of
the returned nonempty chain list is this X, by induction starting
at its singleton base. To retain membership in the master query
list, at each bind append the head list and continuation list via
queryList_bind. Keep the original reference continuation, using the
answer actually supplied by mixed r H. At a turn, k+1 is less than
widthL, so cls_step classifies this very query. By Scheduled and
the classified branch of mix the corresponding physical answer is
the reference answer. This is an implication for a reference query,
not a blanket permission to substitute H at arbitrary physical reads.

## One physical leaf

Apply the proof of Builder.result separately to each builder.
Its Shared argument is only used to rewrite the final source word.
For the unbundled variant omit that rewrite. Keep groupedLeaf,
the cut, group.trace, seed preservation, selectBatch, groupedAddress
and the two transitive memory equations. This yields a ResultLeaf
at seedWords s, tree s.x11, group g₀ and offset i whose nine stored
words are exactly the logical source words. This extraction does
not compare two Batch traces.

Work first on the left. Rewrite the seed with sa. LowerLeaf.reply
is the PRF query at this seed. The very same address as in the
reference calculation and co give the same scatter word. List.ofFn
then gives equality of the physical and reference replies. AtLeaf.values
supplies the coefficients in memory. ResultLeaf.traceAt supplies
the first AtChain, the initial Via, unchanged memory and offset i.
Use leaf_entry for x4 and AtLeaf.index for memory 0x2008.

Induct along Via. At chain entry retain the polynomial words, x4 = f,
x27 = i, the tree at 0x2008 and EndRead at every earlier endpoint
for the corresponding element of E. Use bit-vector casts for the
register statements. At d = 0 the endpoint part is empty. AtChain
fixes x9 = d. In Chain.setup apply LeafPoly.horner_exact as in
[MarkLaw.chain](../../src/SignLogRetainedChain2752.lean). The point
is 22 i + d + 1 ≤ 264, below 2^32. Since L_MAX = 22 this is the
reference evaluation point. Its value is below P_F and hence below
2^129. LeafPoly.value_encode and the limb calculation of initialLive
give live at the specific startOf co f d. Use this value directly
instead of hiding it behind an existential.

Within the chain induct on ViaMarks with the **actual arbitrary**
difference flag. At round k retain live X, the header, the tree and
the preceding endpoints. For a plain chain retain zero pads too.
plainReady or foldReady supplies these at setup. At each step
turn_spec gives Fed, the next live registers, the preserved header
and tree, and the frame on earlier endpoints. The following two
calculations identify the packet *before* applying Scheduled.

* Plain. Generalize PlainAt.query from flag zero to flag b. Its
  only use of AtMark is e.step, valid for all b. Fed.plainCase
  preserves the high limb and all pads. The eight words are
  therefore Address.query at plainAddr l tree f d, k and X. They
  are wireF at the stated indices by oneBlock and hiMaskOf [X] =
  nodeHiBit X. Word one is the tree in both formulas.
* Fold. Write d = plain l + j with j < 9. Use ys a = E.getD a 0.
  Fed.foldCase gives firstIndex below d and its successor below d
  whenever unpadded. Apply readPair with these earlier endpoints.
  Generalize foldQuery in the same way, as it uses only e.step.
  Apply lowerPair as in foldLaw. The schedule index is rounds l − 1 − k,
  equal to widthL l' d − 2 − k. The row pair in pairL is exactly
  this pair. For 12 plain chains the left index is 2p with no
  padding. For 13 it is 2p up to p = 6, then 2p − 1, padding only
  the right side at p = 6. These are both Fold.left and PairWrite.used
  by splitting at the number of pairs. For wireFold the high mask
  is high X + 2 high L + 4 high R. The other seven words agree
  by expansion, as in SignLogRetainedTopQuery.triple with the layer
  and tree kept as parameters.

Now use Scheduled on the identified reference query. FoldRound.result
and chainNodeOf have the same low 121 bits and the same third-word
residue modulo 131, so turn_spec gives live at the next reference X.
Carry the remaining fields by the same frame and pad equations as
plainLaw and foldLaw. No equality of saved-mark buffers was used.

At the end of ViaMarks use Body.path, register preservation and
Endpoint.lo, mid and hi for EndRead at d. Earlier endpoints are in
the frame of this store, since 24 e + c < 24 d for e < d and
c ∈ {0,8,16}. The last Saved preserves them below 0x800000
independently of the flag. For the next chain the coefficient region
starts at 0x5000 and ends before 0x6000. Use Chain.frame' as in
[chain_agree](../../src/Uniform2752JoinLeafDetChain.lean) at each
coefficient address and at 0x2008. Chain.regs preserves x4 and x27.
This re-establishes the induction invariant with E extended by X.

Finally Dispatched.output.words and source_off read each k < 9 from
endpoint plain l + 6 + k/3, at offset 8(k%3). The endpoint is below
plain l + 9 and its three limbs were determined above. Repeat the
argument with sb, co' and hb on the right, rewriting the common
tree. Both sides read the same limbs of the same reference E.

## Scope

The reference tree bound and seed equations must be supplied for
the reached pair of builders. The argument does not assert that
arbitrary paid paths choose the same tree. It yields equality of
all logical source words, without requiring equality of unselected
buffers, addresses outside the inputs, or saved marks on a path
with a nonzero difference flag.
