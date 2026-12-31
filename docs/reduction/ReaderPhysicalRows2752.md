# The row-two copy is determined before the owner succeeds

This closes the two-record label premise in ReaderPhysicalAcross2752.
Use the SignLogRingRead files and the Uniform2752Nonce files at
cbc5f1334. All quantification below is on existing machine objects.
The generalization of AllRows is purely a change to the induction
hypothesis and its indices. No accepted digest, output, or retained
wire is needed.

## Exact targets

Use d p = (Attached.Route.height p).value.toNat, P p = widen (packed p)
and N x = rowNodes (P x.p) (U (sampled x.sk x.h) x.h). The first
target in A5, with the Count and RingRows names opened, is

    theorem beforeOwner {x : Paid} {a : MachineState}
        (rows : OrdinaryRows x a) :
        ∀ i, i < 8 * 2^(d x.p) →
          ordinaryNode a (Row2.dst .labels i) = N x 2 i

Consequently, for x,X : Paid, equal place and key and equal replies
on permitted (.leaf x.p), any two physical seeks with OrdinaryRows
have SameLabels at d x.p. For any right Front ending at that right
physical seek and model seek b, the same comparison holds to b.

## Metadata needed for every column

Open rows.logged to obtain f : Front x d₀ w₀ y u z a b,
a launch and a StoredLog. Open the log as in Snapshot.ofStored.
Write m for the state with meta : Stores.RingMeta.Ordinary z m,
t for the end of the DescentLog, out for the copy and kept for
the frame to a. Let H = Stores.RingMeta.header z. Use the following
three facts at m and at every s with RingRows.Frame m s.

* s.getMem 4096 = H and s.getMem 4112 = 0. Apply the frame at
  the two Safe constants and then meta.head and meta.pad.
* For j < 45, degree s j = Forward.rowCap j. First apply
  Frame.degree_eq. At m, expand degree and identify addr j with
  RingMeta.slot j. Rewrite by meta.saved j, expand item and use
  (read_digits _ _ _ _ _ _).1 from SignLogRingPacked2752. The
  extracted fifth byte equals z.getByte (capAt j) irrespective of
  the digit and route bits. Apply f.ring.parameters.caps j.
  The resulting natural is cap j since each branch of cap is
  below 256. Expand Forward.rowCap and use j ≠ 45.
* For j = 45, degree s j = 35 by definition. In particular
  degree s j < 64 for every j ≤ 45, by this calculation and the
  cases of cap below 45.

Also H.toNat = 231 + (P x.p).val * 2^8. Indeed expand header,
use RingRows.ringPosition f.ring, Packets.pos_lt and the low
eight zero bits of the shifted value to obtain
256 * Packets.pos x.p + 231 exactly as in Retained.rowHeader
after its first rewrite. Apply physicalHeader. This avoids the
Retained.rowTag step entirely. The height is already the index
of StoredLog, hence of path, input, last and out.

## A recursion with no selected column

Use these two equations for N = N x, D = d x.p and h = x.h.

    ∀ i, i < width D 45 → ∀ v, SeedPort m v i 45 →
      closeAt h H (w (initial i 45)) 135 35 (seedRegs h v) = N 45 i

    ∀ j, 2 ≤ j → j < 45 → ∀ i, i < width D j →
      parentAt h H j i (Forward.rowCap j)
        (N (j+1) (2*i%2049), N (j+1) ((2*i+1)%2049)) = N j i

For the first apply portKey f meta port. It only requires this
front, the ordinary metadata and the port frame. Apply portRead
with the numerical header above, meta.head, meta.pad and this key.
Rewrite rowNodeAt with i < 2049 from width_max and conclude by
seedClose with sampled x.sk h. For the second rewrite rowNodeAt
three times. The two child bounds are Nat.mod_lt and the parent
bound follows from width_max. Apply parentClose at the specified
row and site. These are exactly the two branches of signerRows
with H in place of Unpack.tag ret.a and D in place of the
accepted depth. Neither branch inspects a selected path.

For state s let At j s mean

    ∀ i, i < width D j → labelAt s j i = N j i.

Induct on DescentLog h D k s t for k ≤ 44 with Frame m s,
RowInput D (k+1) s and the conditional hypothesis
k+2 ≤ 45 → At (k+2) s. The conclusion is At 2 t.

The done constructor has k = 0 and the hypothesis applies. For
a step with row j = k'+2 from s to s', open row.turn as
u',v',first,tags,lastMem,line,bounds. Apply Line.cells using
width_max, j ≤ 45, the degree bound above, the pad transported
by first and input.setup tags. For each legal column i take
cells.data i. Rewrite the output label using label_move lastMem.

* At j = 45 apply Computed.fresh (tags.seed rfl). Its port from
  u' is a port from m after composing Frame m s, the frame from
  first by congrFun and the port frame. The port and base fields
  themselves are unchanged. Rewrite the header by first and the
  frame, and the degree by 35. The first equation gives At.
* At j < 45 apply Computed.parent using tags.guard and j ≠ 45.
  Rewrite the header and degree, expand labelPair, then use
  label_move first. Apply the conditional hypothesis at both
  children. For b = 0,1 the index (2*i+b)%2049 is below 2049
  and below 2^(D+j+2) since i < 2^(D+j+1) and reduction cannot
  increase the index. This is childFits. The second equation
  gives At.

For the next RowInput move input.ok and input.last by row.frame
and use (bounds input).radix since j ≥ 2. Thus the tail induction
applies with the composed frame and At j s'. This uses no
RowRead.layer or full Params. At k = 44 start from the recorded
input, the reflexive frame and the impossible premise 46 ≤ 45.
The result is At 2 t. For i < 8·2^D use D ≤ 6 from last.hi
to see i < 2049 and rewrite 2^(D+2+1) as 8·2^D. Thus i lies
in width D 2. Compose copiedLabel out last kept with At 2 t.
This proves beforeOwner.

## Equal answers and mixed labels

Apply localLabels in Uniform2752NonceLocalZeros with D in that
theorem set to Bank.book, inclusion by reflexivity, and LocalReads
obtained by ignoring the domain proof and applying the permitted
reply hypothesis. Use the common key. In detail its well-founded
induction compares the two children at smaller Installed.height
at the same place via localOperands. After substituting the
operands, the genuine branch applies deepSame at seedCell with the
common key. The constant branch is reflexive and the other branch
uses deepSame at the now identical packet. unfoldU then gives
equality of the projected cell. No equality on other places is
used.

At the common position expand rowNodes for row two and apply
this equality at site i%2049, degree zero. Apply congrArg limbs.
This gives N X 2 i = N x 2 i after transporting place and key.
Use beforeOwner twice. The nodes are already equal as triples and
both high bounds also follow independently from limbsSmall. Expand
ordinaryNode and load and take components for offsets 0, 8 and
16 as in ReaderPhysicalInputs. Finally compose on the right with
g.pair.labels at that same lane, where g is the right Front.
This gives SameLabels a b in the required direction.

The last paragraph also admits a cross-key specialization. Instead
of localLabels assume equality of the two U values at row two,
degree zero and every used site. Apply congrArg limbs as above.
This weaker input suffices for the label comparison alone.

## Conclusion

In the A5 namespace with Payment open, the unconditional fixed-key
result of this note and ReaderPhysicalAcross is

    theorem offerAcrossCut {x X : Paid} {d w u D W U : MachineState}
        (l : Launch x d w) (c : RingCut x d w u)
        (r : Launch X D W) (C : RingCut X D W U)
        (key : X.sk = x.sk) (place : X.p = x.p)
        (carry : (result X .ht0).2.2 = (result x .ht0).2.2)
        (answers : ∀ q, permitted (.leaf x.p) q → X.h q = x.h q) :
        HasOffer x ↔ HasOffer X

Use firstSeeksWithRows on the successful witness's own cut and
the opposite supplied cut in each direction. Apply the preceding
mixed comparison and the one-sided theorem, inverting equalities
for the converse. This statement does not produce a cut or
identify the upper carries. Those are separate lookup premises.
