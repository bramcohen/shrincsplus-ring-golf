# A typed isolated seek by choosing the unused words

The decision in ReaderNormalizedStart2752 is free to choose its
initializer subject to §1 there. Strengthen that choice **before**
defining the decision. This gives a direct route from focused port
reads to the winning exit. Use a1238fcfea on w8 for the Cap files,
113930c70 for A5 and ReaderFocusedExtension2752 at 5073babdc.
No common initial prefix from a signing invocation is needed.

## 1. Joint initializer

Use the opens of SignLogCapChildNamedPrepared2752 and A5.seekHeaders
with the names in ReaderNormalizedStart2752 §1. Add this predicate
to the conclusion of isolatedStart, where S is its metadata source,
b is the resulting seek and y is any word-sized target.

```lean
def SyntheticData (p : Place) (S b : MachineState) : Prop :=
  Signer.HalfDecode.Table S ∧ FieldsAt S p ∧ Primed p 0 0 S ∧
  Installation (height p) b ∧ Signer.OwnerMenu.Choices b ∧
  RingFields (PathWire.profile p) b
```

In S set PC to 0x69cc and x2 to 0x18d0. Keep the count interval,
initial high data, height, position and target of the old reset.
Write the four digit words at 4328+8*i for i = 0,1,2,3. The first
already equals p.1.val. With k = PathWire.profile p and
r = PathWire.ownerRow 0 k also write

* 4368 receives HT3.word r,
* 0x1900 receives HT3.word k.val,
* 0x1908 receives HT3.dst (PathWire.ownerStart k).

All other words remain zero. The new addresses through 4368
precede 4376 and the two saved pointers are above the last
metadata word at 5544. No new address meets 5120, 0x18f0, the
two low copy sources at 8192 and 8288 onwards, the count interval,
the label area or any output word. Form u with the same PC and
register overrides as in the old construction, recomputing item S
for every metadata slot using this S. The frame equalities still
compare to S itself. No requirement on these new digit values is
imposed by Row2.Output. The synthetic proof of AtClear therefore
goes through unchanged. In particular storage of the extra words
does not require that p be picked by digest zero.

The count projection of HasCounts on C reads precisely
HalfDecode.ptr i j, for i ≤ 11 and j ≤ 435, with value count i j.
The pointers are 0x28200 + 8192*i + 8*j inside the copied interval.
This supplies HalfDecode.Table S. FieldsAt.pos follows by the
position calculation of ReaderFocusedExtension2752 §4 and the
digitAt field by the four writes. For Primed use the specified PC,
stack and height, the old Parameters.of_loaded proof and
(PathData.loaded input).transfer on [0xffb300,0xffb3d0).
Its salt words at 0x70000, 0x70008 and 0x70010 are zero,
as required for the zero salt. For Buffers.path the first three
fields of SavedSlots are exactly the three writes above. Apply
PathWire.stored_zero. For each j the slot is in Fin 36 and the
two words start at 0x70000 + 24*(144+(slot j).val) and eight
bytes later. Both are zero. The pad at offset 16 is also zero
at every slot by pad_nat. Finally Buffers.empty requires zero
on [0x70678,0x70d80), disjoint from all writes. This supplies
Primed on S, with no claim of Primed on b.

## 2. Retaining the installation and the two range proofs

Use the strengthened dispatch of w23 FocusedStart2752 at
b9515d419. In the proof of seekHeaders replace dispatch by
ChoiceKeep.dispatchAbove start.pc start.stack start.depth.
Keep b,run,out and the two additional witnesses inst and high.
Use search_start a ⟨u,rClear,start⟩ out as before. In particular
inst is Installation at this very b. SearchStart.installed alone
would lose steps. For the upper memory use start.frame on the
right alternative of OutsideMenu followed by high. This uses
the direct step proof on w8 and avoids any need to reconcile
different Ready.high projections on the two branches.

For Choices at b take j : Fin 21 and d : Fin 54. The bank base
is 0x800000 + 24*(54*j.val+d.val). The three word addresses
base, base+8, base+16 lie in [0x800000,0x806a50). Indeed the
largest start is 0x800000 + 24*1133 + 16 = 0x806a48.
Use the composed Above u b on each. All three were zero in u. Therefore
Reveal.lowerValue has three zero limbs and OwnerCodec.bytes is
zero, below 2^121 * 131.

For RingFields take i = 1 or 4 ≤ i < 48. The three addresses
of PackValue.triple are 0x70000 + 24*i plus offsets 0,8,16.
All are in [0x70000,0x70480). Apply KeptCopy.inputs from u to
b. Every such word is zero in u, including the field and sibling
destinations. Thus the triple is zero. At i = 1 the capacity
is 2^121 * 135 by reducing the first two entries of Wire.layout
(or checking the four profiles). At i ≥ 4 use OwnerFinish.mark_capacity
with j : Fin 131 of value i−2. The capacity is 2^121 * 131.
This completes SyntheticData.

## 3. Direct application of the ordered proof

In the namespace of normPrepared with the opens of §1 and
ReaderFocusedExtension2752 §2 use the following paper statement.
The bank type is the OwnerModel input function.

```lean
theorem synthetic_prepared {Q : Type} [DecidableEq Q]
    {p : Place} {S b : MachineState} {g : Hash} {c : Fin (newCT 0)}
    (data : SyntheticData p S b)
    (seek : SearchStart (height p) S b)
    (carry : (b.getMem 0x18f0).toNat = c.val)
    (pos : (b.getMem 4320).toNat = Keys.pos p)
    (sel : Selectors b)
    (load : AtLoad (height p) b (fun _ => (0,0)))
    (e : Atom ↪ Q) (z : Q → Ans)
    (read : ∀ i : Ports (height p).count,
      let a := number (sizes (height p)) (fun _ => (0,0)) i
      g (a.query p) = z (e a)) :
    let M := fixed (height p) (fun _ => (0,0)) e
    (M.rootOf z).Good 0 → ¬ M.ovfOf z →
    LogCap.OwnerPass.Prepared g c (answer g p 0) ((M.rootOf z).order 0) b
```

Use focused_rows at b to obtain y and the RowModel. By §3
of that note rewrite the Good and overflow assumptions to y
and the desired order to the order at y. Derive the two side
equations by FixedTree.leftSide and rightSide and List.map_id
as in OwnerEntry.ofFixed. Write tab,f,init,inst,choices,ring for
the components of data. Now use

```lean
normPrepared tab f seek inst model M goodY left right choices carry
  (primedContext init seek ring) (DebitReadback.credit inst).ge okY
  (Prefix.refl (s := b)) (normReserve (height p) (n := 0) (by decide))
```

Here the origin is b and the source of SearchStart is S. These
arguments of normPrepared are independent. The reset is a choice
of state, so the entire prefix charged before b has length zero.
No OwnerEntry with origin b is asserted.

## 4. First exit and scope of the substitution

Unpack Prepared as l,I,s,n,B,order,init,pre,zero,size,room.
The hypothesis of success on the full order is lost at 14
equal to false. The function answer g p 0 is definitionally
response p g since both call the same packet with index zero.
By zero this is Wins at s. Apply Ordered.run with init,
pad s < 14 from zero, size and this win. Compose pre and the
resulting prefix. Unpack Typed at its endpoint t. The first
conjunct after the witnesses is OwnerCodec.Returned, whose pc
and ok give TreeExit t with x10 = 1. ReaderNormalizedStart2752
at_return now gives first zeroExit g b.

Use the joint initializer for every p and y, once and before
the draws. For the prior bounds apply §3 at y = c.val and
the focused g of FocusedOrders2752. The read premise comes
from that note and pos, sel, load from isolated_fields.
For comparison to a completed real invocation use only the
old projections of the same initializer. ReaderPhysicalSynthetic2752
uses SearchStart, OfferAt, target, counters, counts, headers,
zero label loads and high equality, all retained above. Its
proof does not compare the other three digits or path pointers.
The decision must consistently use this strengthened reset.
No equality of executions from two arbitrarily chosen resets
is being inferred. This supplies the first-pass implication
without a new strip induction, subject to the cited Cap and
focused port results. It gives no equality between physical
and synthetic writer outputs.

## 5. Exact row adapter

Use the namespace of ReaderMeasureOwner2752 with the opens
of ReaderMeasureDescent2752 and ReaderOwnerLayout2752 at
230eb322a. Open Uniform2752.GiveUp.LogRows.Orders and its
OwnerModel namespace. Here Row is the type in ReaderMeasureOwner,
and zeroExit and focus are the definitions of ReaderNormalizedStart.
Do not substitute the older FirstOne predicate for first zeroExit.

```lean
def callsAt {D : Finset Query} (C : Calls D)
    (entry : P → Fin (newCT 0) → MachineState)
    (G : ∀ p, Row D p → Hash) : Calls D :=
  { C with ownerExitOne := fun p k v => first zeroExit (G p v) (entry p k) }

noncomputable def factsAt {D : Finset Query}
    (hb : Bank.book ⊆ D) (C : Calls D)
    (entry : P → Fin (newCT 0) → MachineState)
    (G : ∀ p, Row D p → Hash) (p : P) (x : D → Ans)
    (sp : DrawSplit ((layoutDeep D).leaf.J p))
    {w : ℕ} (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (e : Ports w ↪ sp.N)
    (ready : ∀ v : Row D p,
      let z := (sp.equiv v).1
      let c := ownerCarry hb C p x
      let M := model w e
      (M.rootOf z).Good 0 → ¬ M.ovfOf z →
      Prepared (G p v) c (fun j => BitVec.ofFin ((sp.equiv v).2 j))
        ((M.rootOf z).order 0) (entry p c)) :
    OwnerFacts (Uo₀ hb (callsAt C entry G)) p x
```

Here Prepared is LogCap.OwnerPass.Prepared. Apply ownerOfOrders
to the displayed Uo₀, p, x, sp, ownerCarry hb C p x,
(model w e).rootOf and (model w e).ovfOf. The probability
premise is model_short hw e. For run introduce v,good,ok,won.
Rewrite nb_install at this same callsAt. The target reduces to

    p = p ∧ first zeroExit (G p v) (entry p (ownerCarry hb C p x)).

Indeed rec0 only projects ht3, ht2, ht1 and ht0. All four
projections of callsAt reduce to the original calls. This is
also why the carry is computed at x, independently of v.
Use reflexivity and §4 on ready v good ok with won. This
constructs data of type OwnerFacts, hence the use of def.

To specialize, take entry from the joint initializer, G p v =
extend p (focus E p v), sp and e the split and composite port
embedding in FocusedOrders2752. In §3 take the atom embedding
A.cells hdr one x, so the whole port embedding reduces to e.
At the identity permutation the unfocused read on an installed
row equals extend p v. On a block coordinate both sides read
v by freshness and on_row. Conversely any query in D of row
some (.leaf p) has coord, so away from block coordinates both
sides are zero. Apply focused. On each numbered port the E test
passes by FocusedOrders, so atom_read gives read. On each draw
packet the same test passes by Header.member and the public
byte test. Thus draw_response gives the equality of functions
needed to rewrite answer g p 0 in §3. This supplies ready
for every v, including those having no actual payment.
No event is charged for extending the nondraw answers.

For integration keep just one definition of LogRows.ownerCarry.
ReaderMeasureDescent2752 and Uniform2752ReaderCarryLog at 53fba08db
both define the second projection of (Uo₀ hb C).t p x. As
noted by w19 in AuditReaderFactsAt2752 at 160247c8e, derive
ownerCarry_hi directly from congrArg Prod.snd on (Uo₀ hb C).t_hi
when using the measure version. If both source files are needed,
share the declaration and retain the upper Step.carry lemmas.
