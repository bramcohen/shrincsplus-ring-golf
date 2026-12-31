# R9 upper recovery, cuts and the signed continuation

## Proposed Lean statements

These blocks specify theorem targets with paper proofs. ReaderStepsOff2752
and ReaderBytes2752 are proposed interfaces, absent from main. The former
revision reference could not be resolved. The concrete inputs are
[Verifier.Reference.Decoded](../../src/VerifierTyped2752.lean) and
[Wire.Sig2752](../../src/Wire2752Sig.lean). The namespace
`Alias29.U2752.Verifier.Bind`, the predicate `BoundTo` and the theorem
`bind_accepted` below are also proposals. The signed continuation requires
their implementation and proof before it can be used on main.

First isolate the reverse dependency problem. Number columns by naturals.
`same c j` compares **full nodes at depth j from the endpoint**, so
`same c 0` is endpoint identity. `feed c j i` records an actual operand
index in the scheduled pair at reverse depth j. Omit padding. `opened`
means an active earlier issue through this leaf exists. The following
record contains only one-step facts, digit arithmetic and coverage.

~~~lean
structure Cuts where
  p : ℕ
  d : ℕ → ℕ
  D : ℕ → ℕ
  same : ℕ → ℕ → Prop
  feed : ℕ → ℕ → ℕ → Prop
  opened : Prop
  mass : (∑ c ∈ Finset.range (p+9), d c) =
         (∑ c ∈ Finset.range (p+9), D c)
  step : ∀ c < p+9, ∀ j < d c, same c j →
    opened ∧ j < D c ∧ same c (j+1) ∧
      ∀ i, feed c j i → same i 0
  cover : ∀ i < p+6, ∃ c < p+9, i < c ∧
    ∃ j < d c, feed c j i

def Cuts.Done (a : Cuts) : Prop :=
  a.opened ∧ ∀ c < a.p+9, a.d c = a.D c ∧ a.same c (a.d c)

theorem recoverCuts (a : Cuts)
    (tip : ∀ c < a.p+9, a.p+6 ≤ c → a.same c 0) : a.Done
~~~

For the linked calls use the actual first public read index `t`, and
`b` for prescription. Use n = 2 or 3. This formulation separates the
two tests on free reads from deterministic propagation.

~~~lean
theorem linked (n : ℕ) (b : ℕ → Prop) (t : ℕ → ℕ)
    (next : ∀ i, i+1 < n → b i → b (i+1))
    (back : ∀ i, i+1 < n → ¬ b i → ¬ b (i+1))
    (ordered : (∀ i < n, ¬ b i) → ∀ i, i+1 < n → t i < t (i+1))
    (terminal : (∀ i < n, ¬ b i) →
      (∀ i, i+1 < n → t i < t (i+1)) → False) :
    ∀ i < n, b i
~~~

Use a dependent continuation for field evidence. This avoids claiming a
signed opening on the unsigned branch. The root predicate at 4 is agreement
at the key merge, at 3,2,1 it is agreement at the incoming pair of that
layer's judge (the next tree's root), and at 0 it is the owner offer pair.
Each includes a successful reference invocation for that pair. Keep a
separate predicate for the place being active.

~~~lean
def StartAt (P : Alias29.U2754.DigestP.Point)
    (y : Alias29.U2754.Digest.Answer) (Id : ℕ → Site → ℕ → Prop) : Prop :=
  let r := Draw2754P.read P y
  let path := Event.path (Census.tier r.1) r.2
  Id 0 (path.site 1) 0 ∧ Id 0 (Contacts.Sibling path 0) 0

theorem upper (P : Alias29.U2754.DigestP.Point)
    (y : Alias29.U2754.Digest.Answer) (Id : ℕ → Site → ℕ → Prop)
    (a : ℕ → Cuts) (root fields : ℕ → Prop) (active ownerFields : Prop)
    (key : root 4)
    (climb : ∀ l < 4, root (l+1) →
      ∀ c < (a l).p+9, (a l).p+6 ≤ c → (a l).same c 0)
    (judge : ∀ l < 4, root (l+1) → (a l).Done → root l ∧ fields l)
    (atZero : (a 0).opened → active)
    (owner : active → root 0 → StartAt P y Id ∧ ownerFields) :
    active ∧ StartAt P y Id ∧ ownerFields ∧
      ∀ l < 4, (a l).Done ∧ fields l
~~~

Here `fields l` records agreement with the selected data at the leaf,
including its nonce, cuts, ordinary siblings and carry. At l=3 retain
the opposite top operand too. `ownerFields` records the owner siblings.
The next statement specifies their exact use in the proposed namespace
`Alias29.U2752.Verifier.Bind`. The upper continuation takes a specific
issued signature with the same message and salt after transporting its
profile. Its ordinary path includes the owner segment. The final four
arguments come from the signed opening and the lower walk, **not** from
`GateDescentTrace.start` alone.

~~~lean
theorem signedBound {h : Hash} {m : Message} (d : Decoded h m)
    (pk : PublicKey) (s : Wire.Sig2752 (profileIndex d.digest))
    (upperMarks : ∀ i : Fin 131, 46 ≤ i.val →
      (d.fields.marks i).val = (s.marks i).val)
    (last : d.fields.lastTip.val = s.lastTip.val)
    (nonce : ∀ i : Fin 4, (d.fields.leafNonce i).val = (s.leafNonce i).val)
    (top : ∃ x : Alias29.Images.Startup.Node, s.top.val =
      (Last.candidate d.fields.top (Uniform2752.Digest.layout d.digest).2
        x pk / 2^19 / 5) / 75723)
    (leaf : ∀ l : Fin 4, ∃ v : Uniform2752.CountScreen.Draw.Entry l.val,
      v.carry < newCT l.val ∧
      (s.leaf l).val = LayerFields.combined d.fields l v / newCT l.val)
    (path : ∀ i : Fin 36, ∃ cur : ℕ,
      Sibling.Good (Wire.pathMod (profileIndex d.digest) i)
        (d.fields.path i).val cur ∧
      (s.path i).val = pathQuotient (Wire.pathMod (profileIndex d.digest) i)
        (recover (Wire.pathMod (profileIndex d.digest) i)
          (d.fields.path i).val cur))
    (salt : d.fields.salt.val = s.salt.val)
    (guardEq : d.fields.guard.val = s.guard.val)
    (mates : ∀ i : Fin 131, i.val < 46 →
      (d.fields.marks i).val = (s.marks i).val)
    (ring : d.fields.ringNonce.val = s.ringNonce.val) :
    BoundTo d pk s
~~~

## Proof of the rules

For linked, if b 0 fails, induction using back gives failure at every
in-range index. Apply terminal to this and ordered. Otherwise propagate
b 0 with next. This also works for n=0 by eliminating the queried index.

For recoverCuts maintain the following stronger fact at every reached c.
For each j ≤ d c, same c j holds, j ≤ D c, and every actual feed at
depth strictly below j has its endpoint identified. Start with depth
zero. Apply step at j, keeping all previous feeds and adding the current
ones. Thus an identified endpoint proves this entire assertion for its
column and all its operand endpoints. Now use strong induction on
p+8−i, for i < p+9. The last three endpoints are given. For i < p+6
use cover, the induction hypothesis at c > i, and the feed conclusion
at depth d c. This strictly decreasing measure replaces a choice of
a highest offending column. It works even when several witnesses use the
same pair. Taking i=p+5 in cover supplies an executed step, hence opened.
At all columns d ≤ D. A single strict inequality makes the finite sum
strict by Finset.sum_lt_sum, contradicting mass. At depth d, same
therefore identifies the disclosed node at the actual issued cut,
including d=0.

For upper start with key. For l=3,2,1,0 in order apply climb, recoverCuts,
then judge, retaining both conclusions. Use atZero on the opened projection
at 0 and owner at the resulting root. Combine the four stored proofs by
cases on l < 4. For signedBound build BoundTo in field order, splitting
marks at 46 by lt_or_ge. No agreement of profiles is inferred from the
number of path fields.

## Physical specialization and proof of the local implications

Assume the good run of [R9 §3.1](ReaderR9Proof2752.md), its exact physical
placement and opening specifications, and the local trace properties in
[UpperTrace](Uniform2754WorkerThreeUpperTrace.md),
[Selection](Uniform2754WorkerThreeSelection.md) and
[SignerSlots](Uniform2754WorkerThreeSignerSlots.md). In particular the
trace premise is an **occurrence** statement for the accepted machine
walk. An equality of Boolean acceptance functions alone would not imply
it. Use S11 for returned sign fields, R1 for common examined histories
and R7 for the actual chain templates. These machine interfaces remain
necessary when instantiating the statements in Lean.

### First reads and the initial root

For each hash occurrence in the accepting verification, take membership
in the agreed terminal history by completed padding and the actual walk,
then `first_read_of_history`. Use this prefix for every negative mark and
input test, even when the verifier occurrence is cached. Equal packets
share the same first read. Different stages have distinct headers and
hence distinct first times. At a free gate, the free law and the service
answer equation give exactly the tape word at that time. At a prescribed
fixed gate use the installed table word. Active signs follow from Fits,
earliestI_launch and hIL off I. Hence any release used below comes from
an actual active opening.

For the key, acceptance implies that the last answer modulo
⌊2^128/5⌋ equals the public key divided by 5, since the low summand is
less than 5 and the encoding does not wrap. For a double tip the
corresponding terminal test is equality of the site's selected projection
(119 low bits and the residue limb), **one target across all nonces**.
In either application of linked, next follows by substituting the
prescribed reply into the deterministic successor. For back, a prescribed
successor contains the whole previous reply in its operand. At a free
predecessor this hits the indexed intermediate target at its first read,
the Nonterm event in L. For double tips the nonce is part of the index.
For ordered, among free paths a reversed double is case A of R9 §5.3.
For triples first test t₂ < t₁ (B). Otherwise t₁ < t₂ and an inversion
requires t₁ < t₀, with t₀ < t₂ (C) or t₂ < t₀ (D). Each is excluded by L.
For terminal, run_suffix puts the earlier exact reads in the terminal
call's first prefix. Its target hit is then the ordered mark in η.
No multiplication of conditional probabilities occurs here.

The prescribed merge is the unique key merge. Its four limbs recover
the ordered HT3 pair. Take the common successful top tree from usability,
even if there are no player issues yet. The direction bit is determined
by the decoded leaf (HT3 uses leaf ≥ 256). Taking the opposite operand
and dividing by 2^19 and 5 gives the selected mark modulo 75723 and
the top quotient by another division by 75723. Apply
`topQuotient_recover` and `pick_of_top_operand` to identify the same
decoded place and profile as Draw2754P.read. This supplies key.

### Climb and cuts without assuming an issue

At layer l start at the member of the ordered pair on the submitted
side. Run the actual verifier parent list backwards. For a long path
the initial height is zero and for a short path it is one. At upward
turn j the index is the adjusted leaf index divided by 2^(j+1), the
height is the initial height plus j. Thus the selection list uses the
same index and the low bit before division fixes the order even for
equal children. The induction invariant is equality of the current
two-word value at that index and recovery of all siblings already
passed. A free call producing this value fires the single mark.
`localStep_upper_fixed` gives prescription. By Selection §§3,6 a prescribed
examined entry at this site with the selected value is the selected
entry (a duplicate cannot survive successful selection). Unpack the
ordered arguments, retain the opposite child and descend on the path
child. Reuse of a pointer changes neither child. At the leaf sibling
retain the full reconstructed value, hence also its remainder modulo
newCT. Use this rule for single tips and linked for the two calls on
layers 1 and 2. For a double tip the selected second entry determines
the nonce and first answer. The prescribed first request at that nonce
is unique because a new append increments the nonce and reuses make no
new entry. This identifies the last triple without any injectivity
assumption on hash answers. This proves climb.

Here is a total choice of the Cuts data, important because a submitted
leaf need not be known open when entering climb. Use the prepared
physical chain X of that leaf. Use the common issued digits D if an
active issue through the leaf exists anywhere in the terminal walk and
**set D=d otherwise**. The fallback proves mass and makes no grant.
The real case uses validity with target 435,396,434,397 in layer order
0 through 3. The common issued digits follow from repeated visits at
the same tree, leaf and screened judge, by R1. No issue through the same
message is needed.

Put T[c]=widthL l c−1 (41 at the short first HT3 column). At depth j
compare submitted Y and X at index T[c]−j. For j < d[c], set
s=T[c]−1−j. The actual call at s produced the matching successor,
so its free branch would mark. Apply `localStep_upper_chain` at the
first read. Prescription identifies the full live operand (including
bit 40) and, for a fold, both template operands. Thus same at j+1
and same at depth 0 for all real feeds. Availability concerns the
**index** s, which is strictly below T[c]. Public endpoints cannot
supply it, even on value coincidences. The opening rule of
[IssuedLeaves §3.1](Uniform2754WorkerThreeIssuedLeaves.md) gives a
strictly earlier issue through the leaf, so D is in the real case and
T[c]−D[c] ≤ s. This is j < D[c]. This proves step and excludes a
crossing at the first unreleased index regardless of the other operands.

For cover, put m=⌈p/2⌉. For i < p use slot i/2, for p ≤ i < p+6
use m+(i−p)/2. By Draw.readback, wide_iff and covers_iff_visits
the submitted word supplies some offset r < 9 and j < d[p+r]
visiting that slot. Set c=p+r. In the first case i<c outright.
For the slots m,m+1 the delay formula forces r≥4, hence i≤p+3<c.
For m+2 it forces r≥6 and j=0, hence i≤p+5<c. In every case
the scheduled pair contains i, including the single real index of the
odd padded pair. This proves cover. In particular the first forced
opening can be taken at a last-column final step. The recoverCuts proof
now yields the whole screened word and all 129-bit literals.

### Judge, owner and exact fields

Draw.readback identifies the submitted rank with the rank of the now
common digits. The leaf sibling computed in climb has remainder equal
to the submitted carry by its range check, so this is the same carry
as the selected draw. The selected word passes the strict screen.
By `accept_strict_eq_ok` this packet would pass the signer's test.
This is not yet packet equality. A free draw with that word and carry
would fire the judge mark. For positive l use `localStep_upper_fixed`.
For l=0 first use the opened projection. The HT0 address through that
leaf is the full place p₀, so it is active (atZero). Apply the active
owner draw test of [PhysicalMenu §5](Uniform2754WorkerThreePhysicalMenu.md)
and the R free law at the actual first read. The result is a recorded
draw. As in R9 §3.1, even a valid offer with layer and leaf
both zero fails `Physical.upperOffer` because it requires 0 < layer.
The family-3 argument cannot cover that instance.

On either branch the recorded packet is in the single successful
history at this judge. Every earlier offer in that history failed,
since acceptance ends the search. Therefore this very packet is the
accepted one. Its four limbs give the next ordered pair. For l>0 the
issue proving opened supplies a successful child tree with that pair.
Its chosen lower leaf may differ from the submitted one. Selection
retains both children at every join, so the induction continues along
the submitted side. This proves judge without assuming a prior issue
through the entire submitted path.

At the active owner use the same backwards argument at recorded R joins.
The sibling is fixed by the ordered request and side. At the final owner
root the selected entry's saved half pointers and Root.unique give both
degree-zero half labels. Map them by the low direction bit to the path
site and its sibling. For Id take the equality in R9 §3.2 at each actual
reconstructed site and degree. These two equalities give exactly StartAt
and all ordinary owner siblings have been retained. This proves owner.

Finally fix the signed branch. The earlier returned issue at the same
message and salt has the same digest by d.reply, hence the same place,
ticket, profile and slot order. S11 and common visits identify its
reference data with the ones just recovered. Construct the arguments of
signedBound as follows.

* In increasing column order write the layers at offsets 0,21,43,64
  among the 86 upper marks. For offsets 0 through 84 add 46 to get the
  marks index, and use lastTip at 85. The equality is at depth d=D,
  not an equality of digit indices alone. The four identified tip
  nonces give leafNonce in layer order.
* Use the actual top path node as x. Use the four actual submitted
  draw entries as v. Their carry bounds follow from readback. For each
  ordinary edge take cur immediately before the corresponding upward
  turn. The successful sibling check is Sibling.Good. The recovered
  opposite operands are the ones the writer divided for F139, F140–143
  and F144–179 respectively. The encounter order is the verifier order
  because the writer decrements from logical 180 to 144 while descending
  in reverse. This supplies top, leaf and path with the indicated
  witnesses, including the owner edges.
* For the lower continuation follow R9 §3.2 **retaining operand
  equalities**, before erasing them to Event.Mem. At each row start
  with both zero labels. Iterate the unary step to cutDeg on the mate
  and to At on the path. A zero mate cut takes zero steps and uses the
  incoming equality directly. Below row 45 the pair step supplies the
  next two zeros in order. At row 1 retain the selected quarter nonce
  by pin_alias and Ring.unique. The mate endpoints give marks 0–45.
  The active terminal operand gives the guard, using the full 135-class
  value at degree 34 and the zero-extended 128-bit seed at 35. Use the
  same-salt hypothesis for salt. No implication from Event.Mem back to
  literal equality is used.

This supplies the fields of the proposed BoundTo. Applying the proposed
bind_accepted would then identify the bytes for the particular log entry. For an unsigned frame stop at StartAt and use the observed-frame
signal route. Neither branch asserts that a release at a real first read
persists at an arbitrary trial history.
