# S11b and R9b on the same selected return

Paper interface for the physical arm of O5 in SignLogCapIssueTrace2752
(63a354e814), using the owner definitions at bd765d297f. This refines
[Cap issuance](SignLogCapIssuance2752.md) at the point *before* calling
`selected_result`. No invocation of that theorem, service correctness,
`Result`, or acceptance of a logged signature supplies its hypotheses.
The trace supplier still has to exhibit O1–O4 and retain the producer
facts below. The lemma is local to a selected return, with no totality
claim for the owner search.

## Keep the physical witnesses

Fix the paid record x, launch d,w, actual ring and first seek, and the
particular physical callback from s to y with x10=1 on the stopped trace.
Use the physical projections of Front, OwnerInputs from the physical seek
to s, and the physical ChosenOffer. A trace with no comparison run can
use just these projections. In particular use the physical next-bank
opening, never the normalized empty slots. Put k = profile x.p,
r = x.rowIndex, ps = observed k r s, b = x.h (query s),
V = OwnerFinish.input r ps s b, and sa = CapIssue.salt x.entry x.h x.n.
Use the same generated key as the payment. In the general Paid interface
transport x.entry, x.n, x.h, x.m to z,n,h,m by the scan equations before
doing anything with the salt.

Refine the conclusion of SavedSlots.typed, retaining its hypotheses and
adding the two limb equations at s. The following are proposed Lean
conclusions, in the namespaces of the cited files. Here ok is its Ranges
argument. Keep the choice of path **inside** this conclusion.

```lean
∃ path : (i : Fin 36) → Fin (2^104 * Verifier.pathRadix (Wire.pathMod k i)),
  let sig := ok.head.attach (k := k) path
  CapIssue.TypedSig y k sig ∧
  SaltWords sa y ∧
  (∀ i : Fin 36, (OwnerCodec.pathField (owner k) r ps y (144+i.val)).toNat =
    (path i).val)
```

1. Compose HeadTrail.salt from the decoded d through the selected
   handoffs, the first seek storage on the two input words, and
   OwnerInputs.salt. SameSalt.read with Launch.hit gives the two equations
   at s. On each resume extend the equality by transitivity. Only the
   resumed cursor changes, and the frame must cover the two input words.
   If the seek trace has several root hits use the prefix ending at the
   actual hit. No claim about a hit following an arbitrary Ready is needed.
2. Use Front.saved, its menu transfer, Front.header and Front.sources
   as in the first arm of Front.typed. The last uses the actual bank at
   48..68, the previously copied 69..133 and the opening of the selected
   links. Take ok at b. Since expected has no replacement at 0, ok.salt
   bounds the complete triple at s by 2^92. Thus physical_salt gives
   SaltWords sa s, including the pad, without a startup pad premise.
3. Use Done.selected_iff, returned, menu.opening, ready and head_agrees
   with ok.winning exactly as in SavedSlots.typed. Keep the returned
   path Output u of entry.opening at y. For j = 35−i.val below ownerStart k
   take the path witness in the preserved prefix via owner_keeps and
   slot_inverse. Instantiate the prior slots with the actual earlier
   path writers, transporting their word equalities through the path
   span. Even if Stored was already erased to mere bounds, equality of
   the low and high words determines the integer below 2^128 by division
   with remainder. For j at least ownerStart k use owner_strip at
   j−ownerStart k and encoded_field. The bound follows from total k and
   i.val < 36. Use ownerNode_callback with the separated links to identify
   this sibling at s. As in stored_typed, afterPath, the untouched zero
   pads and triple give the displayed tail equality. Head.join now gives
   the last conjunct of TypedSig for this very path and ok.head. The
   other conjuncts are entry, total k, ready and the transferred profile.
   This leaves no existential choice of a different profile or head.
4. Project that last conjunct with headD 0. By CapIssue.field_zero and
   Ranges.head this says
   `(PackValue.triple y.mem 0).toNat = V 0 = sa.val`, the last equality
   by step 2 and salt_triple. Write this left side as
   `2^128 P + 2^64 H + L` by toNat_append with each word below 2^64.
   Reduction modulo 2^64 gives L, division by 2^64 followed by reduction
   gives H, and sa.val < 2^92 gives P = 0. BitVec.eq_of_toNat_eq gives
   SaltWords sa y. Thus O5 needs neither a callback salt frame nor a
   history invariant at 0x70010 for this conclusion.

## A local verifier lemma with four independent cuts

Use Verifier.Reference with Descriptors.profileIndex, FirstPlain.bits,
Keygen.RootPackets.Pair, Uniform2752.Digest.Accepted and Projection.msg.
The proposed conclusion keeps the output alongside the continuation so
a reader can retain the same opening. Parameters are z y : MachineState,
n : Nat, h : Hash, m : Message, pk : PublicKey.

```lean
theorem selected_cuts (a : Accepted) (w : Wire.Sig2752 (profileIndex a))
    (typed : TypedSig y (profileIndex a) w)
    (sw : SaltWords (salt z h n) y)
    (reply : h (msg (salt z h n).val m) = a.val)
    (P : Fin 4 → Pair) (D : (l : Fin 4) → Draw.Entry l.val)
    (owner : LoadedPath.labels a w h = P 0)
    (pass : ∀ l, screen w l (bits h a l (P l)) = some (D l))
    (edge : ∀ i : Fin 3,
      let c := children h a w i.castSucc (D i.castSucc)
      (PathFull.lower h w i c.lf c.tree c.leaf c.sibling).value = some (P i.succ))
    (root :
      let c := children h a w 3 (D 3)
      (PathFull.top h w c.lf c.tree c.leaf c.sibling
        (Uniform2752.Digest.layout a).2 pk).value = some pk) :
    (evalWithAnswerFn h (images2752.run .verify (m,pk,Wire.pack w))).output = some () ∧
    Issued.Path h SignerLog.History.im True (HaltResult z h m pk n) y
```

For arbitrary continuation f, unfold lower, dispatch and path. Rewriting
pass at i.castSucc and edge at i gives f (P i.succ) by Option.bind_some.
Unfold candidate and layers, rewrite owner and apply this equation at
0,1,2. Unfold last and dispatch, rewrite pass at 3 and apply root. Form
d : Decoded h m with digest a, fields w and reply by typed.salt sw.lo
sw.hi sw.pad followed by reply. Then (d.result pk).1.mpr of the candidate
equation gives the first conjunct definitionally. Supply that proof and
the same typed and three sw projections to selected_result for the second.

## Producing the cuts, without assuming verification

At a paid hit unfold selectPhys through the passing pick. Take a to be
the accepted x.a with place x.p and the checked opposite token. From the
absolute scan bound x.i < 2^25 obtain 2^25−(x.n+1) = x.i. Use nonce_index
with the loaded message and the equation for LogCap.answer to get reply.
Substitute the place and use profile_eq before constructing w. This is
the capped selection, with no appeal to an uncapped success execution.

Retain the following relation while constructing each physical record.
A leaf carries the input words, reply and projection at its creation.
A joined record carries those facts and the two child occurrences, their
order, links and matching test at that join. A plain saved pair carries
the same children and order without a parent hash. On an insertion, take
the two operands from the linked slots before writing the parent. On a
bucket match the common bucket is the residue of each operand, on a
comparison take the successful equality. For a cache hit copy the old
witness by its pointer, for rebasing compose each link with the address
translation. For suspended searches keep the map on the occupied prefix
at each depth. An overwrite invalidates the overwritten entry, so copy
the selected subtree witness at the time of each successful handoff,
together with the output fields and the frame to the next handoff.
Later searches need preserve those fields, not all the old pointers.
The top pair is the ordered pair of the common keygen/sign traversal
for the same sk,h. Its generation equation and the opposite token must
be retained. A mere bound on a sibling cannot imply a matching test.
These are precisely producer obligations on the concrete traces.

For each selected path cut the saved subtree at the selected leaf.
Downward induction on its links records the sibling, side, descriptor,
and parent at every level. Reverse the list to evaluate upwards. The
induction invariant after j edges is equality of the current complete
node, the selected index shifted by j, and the next unused field index.
The following checks instantiate the invariant and the four cuts.

* Project ok.head using Ranges.values. V 1 and V (2+j) are the active
  guard and the mate cuts, with the two menu replacements at 2,3.
  V 138 is the selected quarter nonce. Follow the recorded unary suffix
  by induction on remaining count. At zero retain the literal. At a
  positive count the addressed input, degree and all input bits agree,
  hence so do the answer and projection. Use 135 at guard degree 34 if
  reached and 131 otherwise. Start at 13+D46. For rows 45 down to 0
  order the two zeros by the same bit, toggling before reduction modulo
  2049 for the mate. Each next active pair uses these exact operands,
  including the nonce only at row 1. RootWords therefore recovers the
  owner leaf. Apply the upward invariant through the owner, ordering
  only at the last turn. This gives owner with P 0 the actual HT0 offer.
* In field order the group lengths are 4+u+v, 8, 9−u, 8, 7−v for the
  HT1 and HT3 short bits u,v. They sum to 36. At ordinary turns use the
  tail equality above and the parent's match. For B=2^120, sibling t
  and modulus M dividing B, restore M floor(t/M) plus the common residue.
  Otherwise the stored value is 131 floor((t mod B)/M)+floor(t/B).
  Its remainder modulo 131 restores the high digit, and multiplication
  of its quotient by M plus the common residue restores t mod B < B.
  This proves both guards in path_roundtrip, including the M=1 case
  by the dividing rule. Each merged packet has the recorded side,
  height, index, tree and children, so the invariant advances by one.
* P l is the successful callback input at l, D l its decoded entry.
  The preceding descent saved the opposite leaf t modulo C_l as target.
  The same draw packet gives X, the low 144 bits. Its quotient by newNX
  passes the callback cutoff with remainder modulo C_l equal to that
  target. Its rank gives the same digits by induction on the successive
  count intervals, hence the same passing coverage mask. F(140+l) is
  floor(t/C_l), so combined equals t, below LayerCheck.radix by the
  selected width. Apply screen_some. Here and below F means Wire.fields w.
* For HT0 the winningMark address at column j is the bank entry
  54j+53−decoded b j. For HT1..3 use the handoff copies at 69,91,112.
  In column order induct on the remaining steps from T−digit, including
  the shortened first HT3 column. A folded step uses the already equal
  endpoint pairs at schedule(i,n−1), with zero for the unpaired entry.
  Every packet bit therefore agrees, even at a zero-length suffix where
  the literal itself is the endpoint. Use F(134+l) and the final three
  endpoints, then the second kind-9 call for l=1,2. This recovers the
  selected tip. The first sibling is the t from combined. Use the
  upward invariant with adjusted index lf−short·cut/2 and starting
  height short. On layers 0..2 the final order-only turn gives P (l+1).
  Apply Report.finish_iff at the climb/handoff split to obtain edge.
* On layer 3 use PathFull.accepts_iff with the resulting selected child
  x. For opposite y' the shared low 19 bits come from the top match.
  Write floor(y'/2^19) = 5(75723 F139 + token) + rho with rho < 5.
  The generated key residue minus floor(x/2^19) modulo 5 is rho, by
  the common top equation. Thus Last.candidate is y' and in range.
  The final direction orders the saved children, so the three key
  calls give exactly pk by congruence. This supplies root.

For R9 retain this same path, w, the handoff witnesses and the terminal
bytes from typed.halt before erasing them into HaltResult. Uniqueness of
the successful stopped endpoint identifies the actual issued bytes.
There is no uniqueness claim about arbitrary accepted byte strings.
