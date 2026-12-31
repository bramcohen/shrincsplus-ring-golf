# A common record transfer for match and tip

Use the Logical namespace of SignLogHeapRuleMatch2752. The tip module
already depends on it. Keep both physical exit types, both new_rec
proofs and both public transfer statements. Put only their common
memory argument upstream. The following specifications use the same
implicit l, I, H, s, t, n and tw as the original transfer sections.

    structure PlaceAt (l : Layer) (I : Inputs) (H : Heap) (s : MachineState) : Prop where
      here : Here l I H s
      two : 2 ≤ H.active
      room : H.top.recs.length < capacity l H.active

    structure Change (s t : MachineState) (n : ℕ) (tw : Option ℕ) : Prop where
      x4 : t.getReg .x4 = s.getReg .x4
      startEq : TopHash.start t = TopHash.start s
      endEq : (TopHash.slot t).toNat = (TopHash.slot s).toNat + 32
      twinLt : ∀ i, tw = some i → i < n
      twin : ∀ i, tw = some i →
        t.getMem (HT3.Matched.old s i + 24) = TopTwins.flag (s.getMem (HT3.Matched.old s i + 24))
      keepAway : ∀ z : Word, (z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat) → z ≠ s.getReg .x4 →
        (z.toNat < (TopHash.slot s).toNat ∨ (TopHash.slot s).toNat + 32 ≤ z.toNat) →
        (∀ i, tw = some i → z ≠ HT3.Matched.old s i + 24) → t.getMem z = s.getMem z
      tree : t.getMem 0x2008 = s.getMem 0x2008

    def added (H : Heap) (x : Rec) (tw : Option ℕ) : Frame :=
      let rs := H.top.recs
      let rs' := match tw with
        | none => rs
        | some i => rs.set i (rs.getD i ⟨0,0,0,0,0,0⟩).flagged
      ⟨rs' ++ [x], H.top.step, H.top.cur⟩

    def afterAdd (H : Heap) (x : Rec) (tw : Option ℕ) : Heap :=
      { frame := Function.update H.frame H.active (added H x tw)
        active := H.active
        veto := H.veto || tw.isSome }

    theorem PlaceAt.transfer (a : PlaceAt l I H s) (st : Change s t n tw)
        (hn : n = H.top.recs.length) (d4 : 4 ≤ H.active) (x : Rec)
        (new : RecAt t (recAddr l H.active n) x)
        (reg : Regs (afterAdd H x tw) t) :
        Realizes l I (afterAdd H x tw) t

## Proof

Project PlaceAt using here, two and room. Project Change using the
existing exit fields and x4 lemma, mapping TipExit.keep to keepAway.
Use twinLt with an implicit index for twin_lt. The address identity
PlaceAt.old follows by unfolding HT3.Matched.old and rewriting here.start.

For the sixteen names in the generator take the MatchAt statements
with MatchAt l I H s li ri replaced by PlaceAt l I H s and Stored s t v N m tw
by Change s t N tw, including the full length for N in searchMemory.
Use two in place of deep. This removes no hypothesis needed by those
proofs. In particular, keepAway converts the slot and old addresses to
the frame layout. The only old-record exception is offset 24 of the
unique twin. For that record transfer offsets 0, 8 and 16 unchanged,
then apply RecAt.flag with twin for offset 24. For a different index
use rec_plain. Preserve each chain in frames 2 and 3 by chains with
the distinct-frame disjunct, available since d4 excludes both.
Keep the weaker disjunction of chains for shallow callers. Adapt their
calls to use the two projections, without supplying d4 there.

In transfer split the updated frame lookup on equality with H.active.
The new frame length is old length plus one by List.length_set in the
some case and append length in both cases. Room gives the capacity
bound. finish_active supplies the advanced slot and finish_other keeps
every other finish. The old step and cursor follow by word24. The root
is distinct by d4. At an old index below the active length use append
left followed by List.getElem_set when a twin exists. Its index lies
below n by twinLt. Use the two record cases above. At the last index
use append right and new after hn. At another frame use rec_plain
with frame inequality. Apply static, the chain argument, source_keep,
tree and reg to the remaining fields.

In MatchAt.transfer take x to be the pairRec term of matchedFrame.
Rewrite the modulus equality in the existing new_rec result. In
TipAt.transfer use the tipRec term of tipFrame and rewrite hlk, hlab
and hn in new_rec. Use a.four for d4 only here. Both heaps reduce
definitionally to afterAdd at these arguments. Each existing regs proof
therefore has the required type. In particular this does not equate
the two new records or identify the two control states.

## Accounting

Run python3 -I -B docs/reduction/scripts/BootHeapTransfer2752.py on
the frozen signer directory. Digest
c7edf2f430eb03174a75044c66b43253cbf0121d3d7e13690d3f0be31de22703.
Sixteen declarations match modulo the substitutions, comments and
spacing. The last transfer body is charged separately by the same
script and replaced using the proof above. No terminal or residual
candidate affects either file. Drop names, whitespace, comments and
prints. Debit all 110 local bytes and 24 B for W17.BW. From 11153 B
reserve 2200 B for common declarations and helper facts, 1500 B for
projection and transfer adapters, 1800 B for consumer edits and prints.
Check dot notation clients in the append, search, child and match rules
when transcribing. No layout or time credit.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δs |
|---|---:|---|---|---:|---:|---:|
| 10.9.1 W17.HT | 3 | astra-w17 | BootHeapTransfer2752 common preservation for two record writers | 0 | −5519 | 0 |
